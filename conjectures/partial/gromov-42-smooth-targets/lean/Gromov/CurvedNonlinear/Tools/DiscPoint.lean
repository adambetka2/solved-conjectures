module

public import Gromov.CurvedNonlinear.Tools.FiniteLift

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Descent

open MvPowerSeries IsLocalRing Filter
open scoped Classical Topology

variable {ι K : Type} [NormedField K] [IsUltrametricDist K]
variable {κ : Type} {c : disc K} {y : κ → discSeries ι K}
variable {I : Ideal (discSeries ι K)}
variable {S : discSeries κ K →+* discSeries ι K}
    {J : Type} [Fintype J] {z : J → discSeries ι K}
variable {L : Type} [Field L] {ψ : discSeries ι K →+* L} {W : ValuationSubring L}

lemma reduced_peak (I : Ideal (discSeries ι K))
    (hS : substitution y S) (hc : c ≠ 0) (hs : ‖c‖ < 1)
    {f : discSeries κ K} {i} (hi : seriesCoeff f i = 1) :
    ∃ P : MvPolynomial κ (ResidueField (disc K)), P ≠ 0 ∧ discProjection I (S f) =
      MvPolynomial.eval₂Hom (discGround I) (discProjection I ∘ y) P := by
  obtain ⟨P,Q,hQ⟩ := poly_approx f hc
  refine ⟨MvPolynomial.map (residue (disc K)) P,?_,?_⟩
  · intro hn
    have hh := congrArg (fun g => seriesCoeff g i) hQ
    have ha : seriesCoeff (f - discPoly P) i = 1 - P.coeff i := by
      change coeff i (f.val - (P : MvPowerSeries κ (disc K))) = _
      rw [map_sub,MvPolynomial.coeff_coe];exact congrArg (· - P.coeff i) hi
    rw [ha,series_coeff_scale] at hh
    have he := congrArg (residue (disc K)) hh
    have hx : residue (disc K) (P.coeff i) = 0 := by
      rw [← MvPolynomial.coeff_map,hn];rfl
    rw [map_sub,map_one,hx,sub_zero,map_mul,(disc_small c).mpr hs,zero_mul] at he
    exact one_ne_zero he
  rw [← projection_eval,← hS _,← sub_eq_zero,← map_sub,← map_sub,hQ,map_mul,hS.const,
    map_mul,projection_const I hs,zero_mul]

def discPoint (ψ : discSeries ι K →+* L)
    (S : discSeries κ K →+* discSeries ι K) (W : ValuationSubring L) :=
  (∀ f, ψ f ∈ W) ∧ (∀ b : disc K, ‖b‖ < 1 → W.valuation (ψ (constDisc ι b)) < 1) ∧
  ∀ (f : discSeries κ K), (∃ i, seriesCoeff f i = 1) → W.valuation (ψ (S f)) = 1

theorem disc_point (hy : freeResidues (RingHom.ker ψ) y)
    (hS : substitution y S) (hc : c ≠ 0) (hs : ‖c‖ < 1) :
    ∃ W, discPoint ψ S W := by
  let I := RingHom.ker ψ
  let e := MvPolynomial.eval₂Hom (discGround I) (discProjection I ∘ y)
  have he : Ideal.comap e ⊥ ≤ ⊥ := by
    intro x hx
    rw [Ideal.mem_bot];apply hy;rw [map_zero];exact hx
  obtain ⟨U,_,hU,hle⟩ := Ideal.exists_ideal_comap_le_prime _ _ he
  let P := U.comap (discProjection I)
  have hp : P.IsPrime := Ideal.IsPrime.comap _
  have hl : RingHom.ker ψ ≤ P := by
    intro x hx
    rw [Ideal.mem_comap,discProjection,Ideal.Quotient.eq_zero_iff_mem.mpr
      (show x ∈ I ⊔ smallDisc ι K from Ideal.mem_sup_left hx)]
    exact U.zero_mem
  obtain ⟨W,a,ha,hr⟩ := dominate hp hl ψ rfl
  have ha' (x) : (a x : L) = ψ x := DFunLike.congr_fun ha _
  have hh (x) : W.valuation (ψ x) < 1 ↔ discProjection I x ∈ U := by
    rw [← ha',← W.valuation_lt_one_iff,← residue_eq_zero_iff,← RingHom.comp_apply,
      ← RingHom.mem_ker,hr];rfl
  have hw (x) : ψ x ∈ W := by rw [← ha']; exact (a x).property
  refine ⟨W,hw,fun b hb => (hh _).mpr ?_,fun f hf => ?_⟩
  · rw [projection_const I hb];exact U.zero_mem
  obtain ⟨i,hi⟩ := hf
  obtain ⟨A,hA,hf⟩ := reduced_peak I hS hc hs hi
  refine le_antisymm ((W.valuation_le_one_iff _).mpr (hw _)) (not_lt.mp fun ht => ?_)
  have hu := (hh _).mp ht
  rw [hf] at hu
  exact hA (Ideal.mem_bot.mp (hle hu))

lemma span_integral {A B : Type} [CommRing A] [CommRing B]
    (p : A →+* L) (s : B →+* A) (v : J → A)
    (h : ∀ x, nearSpan s v (RingHom.ker p) x)
    (x : A) : IsIntegral (Subfield.closure (Set.range (p.comp s))) (p x) := by
  let F := Subfield.closure (Set.range (p.comp s))
  let V := Submodule.span F (Set.range (p ∘ v))
  have hs (a : A) : p a ∈ V := by
    obtain ⟨d,hd⟩ := h a
    have he := RingHom.mem_ker.mp hd
    rw [map_sub,map_sum,sub_eq_zero] at he
    rw [he]
    apply V.sum_mem
    intro i _
    rw [map_mul]
    exact V.smul_mem (⟨p (s (d i)),Subfield.subset_closure (Set.mem_range_self (d i))⟩ : F)
      (Submodule.subset_span (Set.mem_range_self i))
  have hm (u w) (hu : u ∈ V) (hw : w ∈ V) : u * w ∈ V := by
    have ht (a : A) : p a * w ∈ V := by
      induction hw using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i,rfl⟩ := hy
        rw [Function.comp_apply,← map_mul];exact hs _
      | zero => rw [mul_zero];exact V.zero_mem
      | add y z _ _ h₁ h₂ => rw [mul_add];exact V.add_mem h₁ h₂
      | smul b y _ hy => rw [mul_smul_comm];exact V.smul_mem _ hy
    induction hu using Submodule.span_induction with
    | mem y hy => obtain ⟨i,rfl⟩ := hy; exact ht _
    | zero => rw [zero_mul];exact V.zero_mem
    | add y z _ _ h₁ h₂ => rw [add_mul];exact V.add_mem h₁ h₂
    | smul b y _ hy => rw [smul_mul_assoc];exact V.smul_mem _ hy
  have ho : (1:L) ∈ V := by rw [← map_one p];exact hs _
  let M : Subalgebra F L :=
    { V with
      one_mem' := ho
      mul_mem' := fun {a b} => hm a b
      algebraMap_mem' := fun a => by
        rw [Algebra.algebraMap_eq_smul_one];exact V.smul_mem _ ho }
  exact IsIntegral.of_mem_of_fg M (Submodule.fg_span (Set.finite_range _)) _ (hs _)

theorem disc_normalization [Fintype ι] [CompleteSpace K] (ψ : discSeries ι K →+* L)
    (hc : c ≠ 0) (hs : ‖c‖ < 1) :
    ∃ (κ : Type) (_ : Fintype κ) (y : κ → discSeries ι K)
      (S : discSeries κ K →+* discSeries ι K) (W : ValuationSubring L),
      substitution y S ∧ discPoint ψ S W ∧
      ∀ f, IsIntegral (Subfield.closure (Set.range (ψ.comp S))) (ψ f) := by
  obtain ⟨κ,J,hκ,hJ,y,z,hy,hz⟩ := normalize_residues (RingHom.ker_ne_top ψ) hc hs
  obtain ⟨S,hS⟩ := series_substitute hc hs y
  obtain ⟨W,hW⟩ := disc_point hy hS hc hs
  exact ⟨κ,hκ,y,S,W,hS,hW,span_integral ψ S z (finite_lift hc hs hS hz)⟩

end Gromov.CurvedNonlinear.Characteristic.Simple
end
