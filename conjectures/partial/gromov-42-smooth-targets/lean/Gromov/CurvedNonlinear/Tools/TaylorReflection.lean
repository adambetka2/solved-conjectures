module

public import Gromov.CurvedNonlinear.Remaining.MinimalFailure
public import Gromov.CurvedNonlinear.Tools.CommonKernel
public import Gromov.CurvedNonlinear.Tools.NormalAxes

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

variable {n q : ℕ} {P : Ideal (Pol n q)} {K : Type} [Field K]
    {p : Pol n q →+* K} {W : Submodule (Pol n q) (Row n q)}
    {S : Type} [CommRing S] {ρ : Pol n q →+* S}

def atOrder (b : ℕ) (u : Row n q) :=
  ∀ t : Universal.Slot n, u t ≠ 0 →
    ∃ l : List (Fin n), l.length ≤ b ∧ cell q t.1 t.2 = word (Ambient.next q) l (valueRow q t.1)

lemma finite_order (u : Row n q) : ∃ b, atOrder b u := by
  classical
  choose l hl using fun t : Universal.Slot n => cell_word (q := q) t.1 t.2
  exact ⟨u.support.sup (fun t => (l t).length),fun t ht =>
    ⟨l t,Finset.le_sup (f := fun t => (l t).length) (Finsupp.mem_support_iff.mpr ht),hl t⟩⟩

lemma atOrder.mono {b c : ℕ} {u : Row n q} (h : atOrder b u) (hb : b ≤ c) :
    atOrder c u := by
  intro t ht
  obtain ⟨l,hl,he⟩ := h t ht
  exact ⟨l,hl.trans hb,he⟩

lemma atOrder.add {b : ℕ} {u v : Row n q} (h : atOrder b u) (g : atOrder b v) :
    atOrder b (u+v) := by
  intro t ht
  by_cases he : u t = 0
  · exact g t (by simpa [he] using ht)
  exact h t he

lemma atOrder.smul {b : ℕ} {u : Row n q} (h : atOrder b u) (a : Pol n q) :
    atOrder b (a • u) :=
  fun t ht => h t (fun he => ht (by rw [smul_apply,he,smul_zero]))

def reflects (p : Pol n q →+* K) (ρ : Pol n q →+* S) (k : ℕ) (J : Ideal S) :=
  (∀ a, ρ a ∈ J → depth (horizontal q) p k a) ∧
  ∀ x : S, ∃ d a : Pol n q, p d ≠ 0 ∧ ρ d * x - ρ a ∈ J

def extended (ρ : Pol n q →+* S) (W : Submodule (Pol n q) (Row n q)) :=
  Submodule.span S (Extension.readRow ρ '' (W : Set (Row n q)))

theorem lift_order (p : Pol n q →+* K)
    {z : Extension.Rows n S} (hz : z ∈ extended ρ W) :
    ∃ b, ∀ k (J : Ideal S), reflects p ρ k J →
      ∃ d u, p d ≠ 0 ∧ u ∈ W ∧ atOrder b u ∧ ∀ t, ρ d * z t - ρ (u t) ∈ J := by
  unfold extended at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v,hv,rfl⟩ := hz
    obtain ⟨b,hb⟩ := finite_order v
    exact ⟨b,fun _ _ _ => ⟨1,v,by simp,hv,hb,fun t => by simp [Extension.read_apply]⟩⟩
  | zero =>
    exact ⟨0,fun _ _ _ => ⟨1,0,by simp,W.zero_mem,by simp [atOrder],fun t => by simp⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨b,hb⟩ := hx
    obtain ⟨c,hc⟩ := hy
    refine ⟨max b c,fun k J hJ => ?_⟩
    obtain ⟨d,u,hd,hu,ho,he⟩ := hb k J hJ
    obtain ⟨e,v,hv,hw,ht,hf⟩ := hc k J hJ
    refine ⟨d*e,e • u+d • v,by rw [map_mul]; exact mul_ne_zero hd hv,
      W.add_mem (W.smul_mem e hu) (W.smul_mem d hw),
      ((ho.mono (le_max_left _ _)).smul e).add ((ht.mono (le_max_right _ _)).smul d),fun t => ?_⟩
    simp only [map_mul,add_apply,smul_apply,smul_eq_mul,map_add]
    convert J.add_mem (J.mul_mem_left (ρ e) (he t)) (J.mul_mem_left (ρ d) (hf t)) using 1
    ring
  | smul a x _ hx =>
    obtain ⟨b,hb⟩ := hx
    refine ⟨b,fun k J hJ => ?_⟩
    obtain ⟨d,u,hd,hu,ho,he⟩ := hb k J hJ
    obtain ⟨e,c,hc,ha⟩ := hJ.2 a
    refine ⟨e*d,c • u,by rw [map_mul]; exact mul_ne_zero hc hd,W.smul_mem c hu,ho.smul c,fun t => ?_⟩
    simp only [map_mul,smul_apply,smul_eq_mul]
    convert J.add_mem (J.mul_mem_left (ρ d*x t) ha) (J.mul_mem_left (ρ c) (he t)) using 1
    ring

theorem contraction (hpr : P.IsPrime) (h : Maximal (admissible P) W)
    (hp : RingHom.ker p = (scalars W).radical)
    (hr : ∀ k, ∃ J, reflects p ρ k J)
    {w : Row n q} (hw : Extension.readRow ρ w ∈ extended ρ W) : w ∈ W := by
  classical
  obtain ⟨b,hb⟩ := lift_order p hw
  obtain ⟨c,hc⟩ := finite_order w
  rw [← negligible_eq hpr h hp]
  refine ⟨max c b,fun k => ?_⟩
  obtain ⟨J,hJ⟩ := hr k
  obtain ⟨d,u,hd,hu,ho,he⟩ := hb k J hJ
  let v := d • w + (-1 : Pol n q) • u
  have ht : atOrder (max c b) v :=
    ((hc.mono (le_max_left _ _)).smul d).add ((ho.mono (le_max_right _ _)).smul _)
  have hv : ∀ j, depth (horizontal q) p k (v j) := by
    intro j
    apply hJ.1
    simpa [v,sub_eq_add_neg,Extension.read_apply] using he j
  refine ⟨v.support.image v,?_,d,hd,Submodule.mem_sup.mpr ⟨u,hu,v,?_,by simp [v]⟩⟩
  · intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    exact hv _
  apply distribute
  intro s m
  by_cases hz : v (s,m) = 0
  · simp [hz]
  obtain ⟨l,hl,hl'⟩ := ht (s,m) hz
  exact Submodule.subset_span ⟨v (s,m),Finset.mem_image_of_mem v (Finsupp.mem_support_iff.mpr hz),
    l,hl,s,congrArg (fun y => v (s,m) • y) hl'⟩

theorem horizontal_contraction [Algebra ℚ S] [CharZero K]
    (hpr : P.IsPrime) (h : Maximal (admissible P) W)
    (hp : RingHom.ker p = (scalars W).radical) (hf : Slice.Fractions p)
    (E : Fin n → Derivation ℚ S S) (hc : Commutes E)
    (r : S →+* K) (hr : r.comp ρ = p)
    (ht : ∀ i f, E i (ρ f) = ρ (horizontal q i f))
    (w : Row n q) : Extension.readRow ρ w ∈ extended ρ W ↔ w ∈ W := by
  refine ⟨contraction hpr h hp ?_,fun hw => Submodule.subset_span ⟨w,hw,rfl⟩⟩
  exact normal_approximation _ p E r ρ commute hc hr ht hf

open MvPowerSeries

theorem shift_commutes [CharZero K] :
    Commutes (shift (K := K) (n := n)) := by
  intro i j f
  change pderiv (some i) (pderiv (some j) f) = pderiv (some j) (pderiv (some i) f)
  ext a
  by_cases h : i = j
  · rw [h]
  simp only [coeff_pderiv,add_apply,Finsupp.single_apply,Option.some.injEq,
    h,Ne.symm h,ite_false,add_zero]
  rw [add_right_comm a,mul_right_comm]

theorem taylor_contraction [CharZero K] (hpr : P.IsPrime) (h : Maximal (admissible P) W)
    (hp : RingHom.ker p = (scalars W).radical) (hf : Slice.Fractions p)
    (w : Row n q) : Extension.readRow (expand p) w ∈ extended (expand p) W ↔ w ∈ W := by
  apply horizontal_contraction hpr h hp hf shift shift_commutes constantCoeff _ shift_expand
  exact RingHom.ext fun a => by rw [RingHom.comp_apply,expand,Slice.pull,Slice.base_const]

theorem minimal_reflection [CharZero K] (hm : RingHom.ker p ∈ (I n q).minimalPrimes)
    (hf : Slice.Fractions p) : Extension.ideal (expand p) ≠ ⊤ := by
  obtain ⟨W,hW⟩ := maximal_system hm.1.2
  obtain ⟨hs,hl⟩ := support hm.1.1 hW
  have he : RingHom.ker p = (scalars W).radical :=
    le_antisymm (hm.2 ⟨hs.1.1,fun a ha => hs.1.2 (fun s => hW.1.2.1 (ha s))⟩ hl) hl
  have hsub : Extension.systemRows (expand p) ≤ extended (expand p) W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    exact Submodule.subset_span ⟨v,hW.1.2.1 (Submodule.subset_span hv),rfl⟩
  intro h
  have ho : (1 : Pol n q) ∈ scalars W := by
    intro s
    rw [one_smul]
    apply (taylor_contraction hm.1.1 hW he hf _).mp
    rw [system_top (lift p) h] at hsub
    exact hsub Submodule.mem_top
  exact hm.1.1.one_notMem (hW.1.2.2 ho)

theorem reflection_criterion (hpr : P.IsPrime) :
    I n q ≤ P ↔ ∃ (K : Type) (_ : Field K) (_ : CharZero K) (p : Pol n q →+* K),
      Slice.Fractions p ∧ RingHom.ker p ≤ P ∧ Extension.ideal (expand p) ≠ ⊤ := by
  constructor
  · intro hi
    obtain ⟨Q,hm,hl⟩ := Ideal.exists_minimalPrimes_le hi
    obtain ⟨L,hL,r,rfl,hf⟩ := fraction_at Q hm.1.1
    have : CharZero L := (RingHom.charZero_iff
      (r.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
    exact ⟨L,hL,this,r,hf,hl,minimal_reflection hm hf⟩
  rintro ⟨L,hL,hC,r,_,hl,h⟩
  intro a ha
  apply hl
  by_contra he
  have hu : IsUnit (expand r a) := by
    rw [isUnit_iff_constantCoeff,expand,Slice.pull,Slice.base_const]
    exact isUnit_iff_ne_zero.mpr he
  apply h
  apply Ideal.eq_top_of_isUnit_mem _ _ hu
  intro s
  rw [Function.comp_apply,← Extension.read_smul]
  exact Extension.read_mem _ _ (ha s)

open Gromov.CurvedNonlinear.Frontier

def formal_failure (P : Ideal (Pol n q)) :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (p : Pol n q →+* K),
    Slice.Fractions p ∧ RingHom.ker p < P ∧ ¬Bounded (RingHom.ker p) ∧
      Extension.ideal (expand p) ≠ ⊤

theorem formal_obstruction (hn : 0 < n) (hq : slots n < q) (h : ¬Case42 n q) :
    ∃ P : Ideal (Pol n q), Minimal bad P ∧ Slice.Tangential (horizontal q) P ∧
      formal_failure P ∧
      ∀ (K : Type) [Field K] [CharZero K] (p : Pol n q →+* K), RingHom.ker p = P →
        Extension.ideal (expand p) = ⊤ := by
  obtain ⟨P,hP,_,ht,_⟩ := minimal_failure hn hq h
  obtain ⟨hp,hi,hb⟩ := hP.1
  refine ⟨P,hP,ht,?_,fun K _ _ p he => unit_ideal hn hq (by rwa [he])⟩
  obtain ⟨Q,hm,hl⟩ := Ideal.exists_minimalPrimes_le hi
  obtain ⟨L,hL,r,rfl,hf⟩ := fraction_at Q hm.1.1
  have : CharZero L := (RingHom.charZero_iff
    (r.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  have hu := Extension.bad_component hn hq (Extension.size hn hq)
    (show System (horizontal q) (Ambient.next q) (equations row) from
      ⟨next_product _,equations_closed _⟩) le_rfl hp hb hm hl
  exact ⟨L,hL,this,r,hf,lt_of_le_of_ne hl (fun he => hu (he.symm ▸ no_test_bound P hb)),
    hu,minimal_reflection hm hf⟩

theorem formal_reduction
    (hf : ∀ n q, HigherNullity n q → ∀ P : Ideal (Pol n q),
      P.IsPrime → ¬Ambient.Tests P → Slice.Tangential (horizontal q) P → ¬formal_failure P) :
    Conjecture42 := by
  apply conjecture42_iff_higher_nullity.mpr
  intro n q hq
  by_contra hh
  have hn : 0 < n := by have := hq.2; omega
  obtain ⟨P,hP,ht,he,_⟩ := formal_obstruction hn hq.1 hh
  exact hf n q hq P hP.1.1 hP.1.2.2 ht he

end Gromov.CurvedNonlinear.Characteristic.Simple
end
