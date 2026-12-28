module

public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Gromov.CurvedNonlinear.Tools.BracketNorm

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Degeneration Descent

open MvPowerSeries
open scoped Classical

variable {ι R F : Type} [Fintype ι] [CommRing R] [Algebra ℚ R]
    [Field F] [CharZero F] {p : MvPolynomial ι R →+* F} {D : ι → Derivation ℚ R R}

def phaseD (D : ι → Derivation ℚ R R) :
    ι ⊕ ι → Derivation ℚ (MvPolynomial ι R) (MvPolynomial ι R)
  | .inl i => Slice.lift (D i)
  | .inr i => (MvPolynomial.pderiv i).restrictScalars ℚ

lemma phase_commute (hd : Commutes D) : Commutes (phaseD D) := by
  intro i j f
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change dx (D i) (dx (D j) f) = dx (D j) (dx (D i) f)
      ext d; simp only [dx_coeff,hd i j]
    | inr j => exact dx_pderiv (D i) j f
  | inr i =>
    cases j with
    | inl j => exact (dx_pderiv (D j) i f).symm
    | inr j => exact MvPolynomial.pderiv_comm i j f

lemma phase_skew (D : ι → Derivation ℚ R R) (f g : MvPolynomial ι R) :
    skew (phaseD D) Sum.inr Sum.inl f g = poisson D f g := rfl

variable {σ τ : Type}

def firstAxis (ι : Type) : ι ↪ ι ⊕ ι := ⟨Sum.inl,Sum.inl_injective⟩
def someAxis (ι : Type) : ι ↪ Option ι := ⟨some,Option.some_injective _⟩

def horizontalPart (ι F : Type) [Fintype ι] [Field F] :
    MvPowerSeries (Option ι) F →+* MvPowerSeries (ι ⊕ ι) F :=
  (rename (firstAxis ι)).toRingHom.comp (killCompl (someAxis ι)).toRingHom

variable [DecidableEq ι] [DecidableEq (ι ⊕ ι)]

lemma horizontal_coeff (hd : Commutes D) (p : MvPolynomial ι R →+* F) (x : R) (a : ι →₀ ℕ) :
    coeff (Finsupp.embDomain (firstAxis ι) a)
      (Slice.taylor (phase_commute hd) p (MvPolynomial.C x)) =
    coeff (Finsupp.embDomain (someAxis ι) a)
      (Slice.base hd (p.comp MvPolynomial.C) 0 0 x) := by
  induction a using Slice.power_induction generalizing x with
  | base =>
    rw [Finsupp.embDomain_zero,Finsupp.embDomain_zero,coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply,Slice.taylor_const,Slice.base_const];rfl
  | step a i ih =>
    rw [Finsupp.embDomain_add,Finsupp.embDomain_add,Slice.unit,Finsupp.embDomain_single,
      Finsupp.embDomain_single]
    apply mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero (a i) : (a i : F)+1 ≠ 0)
    have hL := coeff_pderiv (i := firstAxis ι i) (Slice.taylor (phase_commute hd) p
      (MvPolynomial.C x)) (Finsupp.embDomain (firstAxis ι) a)
    have hR := coeff_pderiv (i := someAxis ι i) (Slice.base hd (p.comp MvPolynomial.C) 0 0 x)
      (Finsupp.embDomain (someAxis ι) a)
    rw [Finsupp.embDomain_apply_self] at hL hR
    rw [← hL,← hR,Slice.taylor_shift,show firstAxis ι i = Sum.inl i from rfl,
      show someAxis ι i = some i from rfl,Slice.base_some,show phaseD D (.inl i) (MvPolynomial.C x) =
        MvPolynomial.C (D i x) from dx_C (D i) x]
    exact ih _

omit [DecidableEq ι] in
lemma vertical_zero (hd : Commutes D) (p : MvPolynomial ι R →+* F) (x : R)
    {a : ι ⊕ ι →₀ ℕ} (ha : a ∉ Set.range (Finsupp.embDomain (firstAxis ι))) :
    coeff a (Slice.taylor (phase_commute hd) p (MvPolynomial.C x)) = 0 := by
  rw [Finsupp.mem_range_embDomain_iff,Set.not_subset] at ha
  obtain ⟨i,hi,hi'⟩ := ha
  cases i with
  | inl i => exact False.elim (hi' ⟨i,rfl⟩)
  | inr i =>
    have hh : Slice.unit (Sum.inr i) ≤ a := Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
    conv_lhs => rw [← tsub_add_cancel_of_le hh]
    rw [← map_zero (coeff (a - Slice.unit (Sum.inr i) + Slice.unit (Sum.inr i)) :
      MvPowerSeries (ι ⊕ ι) F →ₗ[F] F)]
    apply Slice.next_coeff
    rw [Slice.taylor_shift,show phaseD D (.inr i) (MvPolynomial.C x) = 0 from
      MvPolynomial.pderiv_C,map_zero,map_zero,map_zero,map_zero]

lemma phase_base (hd : Commutes D) (p : MvPolynomial ι R →+* F) (x : R) :
    Slice.taylor (phase_commute hd) p (MvPolynomial.C x) =
      horizontalPart ι F (Slice.base hd (p.comp MvPolynomial.C) 0 0 x) := by
  ext a
  change _ = coeff a (rename (firstAxis ι)
    (killCompl (someAxis ι) (Slice.base hd (p.comp MvPolynomial.C) 0 0 x)))
  by_cases ha : a ∈ Set.range (Finsupp.embDomain (firstAxis ι))
  · obtain ⟨a,rfl⟩ := ha
    rw [coeff_embDomain_rename,coeff_killCompl]
    exact horizontal_coeff hd p x a
  rw [vertical_zero hd p x ha,coeff_rename_eq_zero]
  · rintro ⟨b,hb⟩
    exact ha ⟨b,by rw [Finsupp.embDomain_eq_mapDomain,hb]⟩

end Gromov.CurvedNonlinear.Characteristic.Simple
end
