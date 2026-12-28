module

public import Gromov.CurvedNonlinear.Tools.RowFrame

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open IsLocalRing
open scoped Classical

variable {n q : ℕ} {K : Type} [Field K]
    {p : Pol n q →+* K} {W : Submodule (Pol n q) (Row n q)}
    {P J : Ideal (Pol n q)} {V : ValuationSubring K}

def hasCenter (p : Pol n q →+* K) (V : ValuationSubring K) (J : Ideal (Pol n q)) :=
  (∀ a, p a ∈ V) ∧ (∀ a, a ∈ J ↔ V.valuation (p a) < 1)

lemma hasCenter.unit (hc : hasCenter p V J) {a : Pol n q} (ha : a ∉ J) :
    V.valuation (p a) = 1 :=
  le_antisymm ((V.valuation_le_one_iff _).mpr (hc.1 a))
    (le_of_not_gt (mt (hc.2 _).mpr ha))

theorem integral_observer (h : Maximal (admissible P) W)
    (hs : Stable (horizontal q) J) (hl : (scalars W).radical < J) (hj : J ≤ P)
    (hc : hasCenter p V J) (φ : Row n q →+ K)
    (ha : ∀ a w, φ (a • w) = p a * φ w) (hz : ∀ w ∈ W, φ w = 0)
    (hi : ∀ u, φ (atTerm q u) ∈ V) (u : Term n) :
    V.valuation (φ (atTerm q u)) < 1 := by
  let U : Submodule (Pol n q) (Row n q) := {
    carrier := {w | V.valuation (φ w) < 1}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      change V.valuation (φ (x+y)) < 1
      rw [map_add]
      exact lt_of_le_of_lt (V.valuation.map_add _ _) (max_lt hx hy)
    smul_mem' := by
      intro a x hx
      change V.valuation (φ (a • x)) < 1
      rw [ha,map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ((V.valuation_le_one_iff _).mpr
        (hc.1 a))) hx }
  have hw : W ≤ U := by
    intro w hw
    change V.valuation (φ w) < 1
    rw [hz w hw,map_zero]
    exact zero_lt_one
  have hm (a) (ha' : a ∈ J) (s l) : a • baseWord q s l ∈ U := by
    change V.valuation (φ (a • atTerm q (s,l))) < 1
    rw [ha,map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le ((V.valuation_le_one_iff _).mpr
      (hi _))) ((hc.2 _).mp ha')
  obtain ⟨b,hb,hb'⟩ := support_collapse h hs hl U hw hm
  obtain ⟨k,hk⟩ := hb' u.1 u.2
  change V.valuation (φ (b^k • atTerm q u)) < 1 at hk
  rwa [ha,map_pow,map_mul,map_pow,hc.unit (mt (@hj b) hb),one_pow,one_mul] at hk

lemma domination_center (hj : J.IsPrime) (hl : RingHom.ker p ≤ J) :
    ∃ V, hasCenter p V J := by
  obtain ⟨V,ρ,hρ,he⟩ := dominate hj hl p rfl
  refine ⟨V,?_⟩
  rw [← hρ,← he]
  exact ⟨fun x => (ρ x).property,fun x => by
    rw [RingHom.mem_ker,RingHom.comp_apply,residue_eq_zero_iff]
    exact V.valuation_lt_one_iff _⟩

def localEntry (p : Pol n q →+* K) (J : Ideal (Pol n q)) (x : K) :=
  ∃ a ∉ J, ∃ b, p a * x = p b

lemma localEntry.integral (hc : hasCenter p V J) {x : K} (hx : localEntry p J x) :
    x ∈ V := by
  obtain ⟨a,ha,b,hb⟩ := hx
  have hh := (V.valuation_le_one_iff _).mpr (hc.1 b)
  rwa [← hb,map_mul,hc.unit ha,one_mul,V.valuation_le_one_iff] at hh

lemma localEntry.add (hj : J.IsPrime) {x y : K} (hx : localEntry p J x) (hy : localEntry p J y) :
    localEntry p J (x+y) := by
  obtain ⟨a,ha,b,hb⟩ := hx
  obtain ⟨c,hc,d,hd⟩ := hy
  refine ⟨a*c,hj.mul_notMem ha hc,c*b+a*d,?_⟩
  rw [map_add,map_mul,map_mul,map_mul,← hb,← hd]
  ring

lemma localEntry.mul (hj : J.IsPrime) {x y : K} (hx : localEntry p J x) (hy : localEntry p J y) :
    localEntry p J (x*y) := by
  obtain ⟨a,ha,b,hb⟩ := hx
  obtain ⟨c,hc,d,hd⟩ := hy
  refine ⟨a*c,hj.mul_notMem ha hc,b*d,?_⟩
  rw [map_mul,map_mul,← hb,← hd]
  ring

lemma local_sum (hj : J.IsPrime) {ι : Type} [Fintype ι] {w : ι → K}
    (h : ∀ i, localEntry p J (w i)) : localEntry p J (∑ i, w i) := by
  apply Finset.sum_induction w (localEntry p J) (fun _ _ => localEntry.add hj)
  · exact ⟨1,hj.one_notMem,0,by simp⟩
  exact fun i _ => h i

variable [CharZero K] {E : Fin n → Derivation ℚ K K}

lemma localEntry.derive (hj : J.IsPrime) (hd : ∀ i a, E i (p a) = p (horizontal q i a))
    {x : K} (hx : localEntry p J x) (i : Fin n) : localEntry p J (E i x) := by
  obtain ⟨a,ha,b,hb⟩ := hx
  have he := congrArg (E i) hb
  rw [Derivation.leibniz,hd,hd,smul_eq_mul,smul_eq_mul] at he
  refine ⟨a*a,hj.mul_notMem ha ha,a*horizontal q i b-b*horizontal q i a,?_⟩
  rw [map_sub,map_mul,map_mul,map_mul,← he,← hb]
  ring

omit [CharZero K] in
lemma local_denominator (hf : Slice.Fractions p) {ι : Type} [Fintype ι] (g : ι → K) :
    ∃ f ∉ RingHom.ker p, ∀ J : Ideal (Pol n q), f ∉ J → ∀ i, localEntry p J (g i) := by
  choose a b ha hb using fun i => hf (g i)
  refine ⟨∏ i, a i,?_,fun J hJ i => ⟨a i,?_,b i,(hb i).symm⟩⟩
  · rw [RingHom.mem_ker,map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ha i
  exact fun h => hJ (J.mem_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)) h)

variable {d : ℕ}

theorem frame_isolated (h : Maximal (admissible P) W)
    (he : RingHom.ker p = (scalars W).radical) (hf : Slice.Fractions p)
    (hd : ∀ i x, E i (p x) = p (horizontal q i x)) (hpos : 0 < d)
    (B : RowFrame p E W d) :
    ∃ f, isolated (horizontal q) (scalars W).radical P f := by
  obtain ⟨u,j,hz⟩ := frame_nonzero B hpos
  let g : (Fin n × Fin d × Fin d) ⊕ (SymSlot n × Fin d) ⊕ Unit → K :=
    Sum.elim (fun t => B.A t.1 t.2.1 t.2.2)
      (Sum.elim (fun t => B.term (t.1,[]) t.2) (fun _ => (B.term u j)⁻¹))
  obtain ⟨f,hf',h⟩ := local_denominator hf g
  refine ⟨f,by rwa [← he],fun J hj hs hl hJ => ?_⟩
  by_contra hn
  have ha (v : Term n) (k) : localEntry p J (B.term v k) := by
    obtain ⟨s,l⟩ := v
    induction l generalizing k with
    | nil => exact h J hn (.inr (.inl (s,k)))
    | cons i l ih =>
      change localEntry p J (B.term (advance i (s,l)) k)
      rw [B.step,Pi.add_apply,Matrix.mulVec,dotProduct]
      refine localEntry.add hj ((ih k).derive hj hd i) (local_sum hj ?_)
      exact fun r => localEntry.mul hj (h J hn (.inl (i,k,r))) (ih r)
  obtain ⟨V,hv⟩ := domination_center hj (he.trans_le hl.le)
  let φ : Row n q →+ K := (Pi.evalAddMonoidHom (fun _ : Fin d => K) j).comp B.Y
  have hh : V.valuation (B.term u j) < 1 := integral_observer ‹Maximal (admissible P) W›
    hs hl hJ hv φ (fun a w => by simp [φ,B.scale]) (fun w hw => by simp [φ,B.zero w hw])
    (fun v => (ha v j).integral hv) u
  have hi : (B.term u j)⁻¹ ∈ V := (h J hn (.inr (.inr ()))).integral hv
  have hn' := lt_of_le_of_lt (mul_le_of_le_one_left zero_le
    ((V.valuation_le_one_iff _).mpr hi)) hh
  rw [← map_mul,inv_mul_cancel₀ hz,map_one] at hn'
  exact lt_irrefl _ hn'

theorem stationary_frame (hn : 0 < n) (hq : slots n < q)
    (hp : P.IsPrime) (ht : ¬Ambient.Tests P) (h : Maximal (admissible P) W) :
    ∃ (J : Ideal (Pol n q)) (L : Type) (_ : Field L) (_ : CharZero L)
      (u : Pol n q →+* L) (T : Fin n → Derivation ℚ L L) (V : ValuationSubring L)
      (d : ℕ), Stable (horizontal q) J ∧ (scalars W).radical < J ∧ J ≤ P ∧
        RingHom.ker u = (scalars W).radical ∧ Slice.Fractions u ∧
        hasCenter u V J ∧ Commutes T ∧ (∀ i x, T i (u x) = u (horizontal q i x)) ∧
        (∀ i x, V.valuation (T i x) ≤ V.valuation x) ∧ 0 < d ∧ Nonempty (RowFrame u T W d) := by
  obtain ⟨hs,hl⟩ := support_stable hn hq hp ht h
  have hr := (support hp h).1.1.1
  obtain ⟨f,hf⟩ : ∃ f, isolated (horizontal q) (scalars W).radical P f := by
    obtain ⟨F,hF,v,he,hv⟩ := fraction_at _ hr
    have : CharZero F := (RingHom.charZero_iff
      (v.comp (algebraMap ℚ _)).injective).mp inferInstance
    rw [← he] at hs
    choose D hD using fun i => Conormal.extend (p := v) (horizontal q i) (hs i)
    obtain ⟨d,hd,⟨B⟩⟩ := positive_frame hn hq hp ht h he hv hD
    exact frame_isolated h he hv hD hd B
  obtain ⟨T,F,hF,hC,v,D,U,hT,hT',hP,he,hv⟩ := faithful_place hp hr hs hl hf
  obtain ⟨_,_,hd,hD,hU,hu,hc⟩ := hv
  obtain ⟨d,hd',hB⟩ := positive_frame hn hq hp ht h he hd hD
  exact ⟨T,F,hF,hC,v,D,U,d,hT,hT',hP,he,hd,⟨hu,hc⟩,commute_extension hd commute hD,
    hD,hU,hd',hB⟩

end Gromov.CurvedNonlinear.Characteristic.Simple
end
