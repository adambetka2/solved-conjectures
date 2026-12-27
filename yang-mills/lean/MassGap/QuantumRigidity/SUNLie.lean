module

public import MassGap.QuantumRigidity.SUNHaar
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix
open Matrix NormedSpace

namespace YMMassGap.SUNRigidity

variable {N : ℕ}

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

def sunLieAlgebra (N : ℕ) : Submodule ℝ (Mat N) where
  carrier := {X | Xᴴ = -X ∧ X.trace = 0}
  add_mem' {X Y} hX hY := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_add, hX.1, hY.1, neg_add]
    · rw [Matrix.trace_add, hX.2, hY.2, add_zero]
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c {X} hX := by
    refine ⟨?_, ?_⟩
    · ext i j
      have hij := congrFun (congrFun hX.1 i) j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.neg_apply,
        Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal] at hij ⊢
      rw [hij]; ring
    · rw [Matrix.trace_smul, hX.2, smul_zero]

theorem lie_skew (X : sunLieAlgebra N) : (X.val)ᴴ = -X.val := X.property.1

theorem lie_trace (X : sunLieAlgebra N) : X.val.trace = 0 := X.property.2

theorem skewHermitian_diag (X : Mat N) (hX : Xᴴ = -X) :
    ∃ U : Matrix.unitaryGroup (Fin N) ℂ, ∃ d : Fin N → ℂ,
      X = U.val * Matrix.diagonal d * U.valᴴ := by
  let A : Mat N := Complex.I • X
  have hA : A.IsHermitian := by
    change (Complex.I • X)ᴴ = Complex.I • X
    rw [Matrix.conjTranspose_smul, hX, Complex.star_def, Complex.conj_I, neg_smul, smul_neg,
      neg_neg]
  let U := hA.eigenvectorUnitary
  let d0 : Fin N → ℂ := RCLike.ofReal ∘ hA.eigenvalues
  let d : Fin N → ℂ := fun i => -Complex.I * d0 i
  refine ⟨U, d, ?_⟩
  have hs : A = U.val * Matrix.diagonal d0 * U.valᴴ := by
    simpa only [U, d0, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have hsmul : (-Complex.I) • A = X := by
    dsimp [A]
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hd : (-Complex.I) • Matrix.diagonal d0 = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, d, hij, Matrix.smul_apply]
  calc
    X = (-Complex.I) • A := hsmul.symm
    _ = U.val * ((-Complex.I) • Matrix.diagonal d0) * U.valᴴ := by rw [hs, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by rw [hd]

theorem det_exp_skew (X : Mat N) (hX : Xᴴ = -X) :
    (NormedSpace.exp X).det = Complex.exp X.trace := by
  obtain ⟨U, d, hUd⟩ := skewHermitian_diag X hX
  have hUU : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have hUinv : U.val⁻¹ = U.valᴴ := Matrix.inv_eq_right_inv hUU
  have hu : IsUnit U.val := Unitary.isUnit_coe
  have htr : X.trace = ∑ i, d i := by
    rw [hUd, Matrix.trace_mul_comm, ← mul_assoc,
      show U.valᴴ * U.val = 1 from Matrix.mem_unitaryGroup_iff'.mp U.property,
      one_mul, Matrix.trace_diagonal]
  rw [htr, hUd, ← hUinv, Matrix.exp_conj _ _ hu, Matrix.exp_diagonal, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_diagonal]
  simp only [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  rw [Complex.exp_sum]
  have hdet : U.val.det * U.val⁻¹.det = 1 := by
    rw [← Matrix.det_mul, hUinv, hUU, Matrix.det_one]
  rw [mul_comm U.val.det, mul_assoc, hdet, mul_one]

theorem exp_mem_sun (X : sunLieAlgebra N) :
    NormedSpace.exp X.val ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, lie_skew,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl X.val).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  · rw [det_exp_skew _ (lie_skew X), lie_trace X, Complex.exp_zero]

def lieFlow (X : sunLieAlgebra N) (t : ℝ) : SUN N :=
  ⟨NormedSpace.exp (t • X).val, exp_mem_sun (t • X)⟩

theorem lieFlow_zero (X : sunLieAlgebra N) : lieFlow X 0 = 1 := by
  apply Subtype.ext
  change NormedSpace.exp ((0 : ℝ) • X.val) = _
  rw [zero_smul, NormedSpace.exp_zero]
  rfl

theorem lieFlow_add (X : sunLieAlgebra N) (s t : ℝ) :
    lieFlow X (s + t) = lieFlow X s * lieFlow X t := by
  apply Subtype.ext
  change NormedSpace.exp ((s+t) • X.val) = NormedSpace.exp (s • X.val) *
    NormedSpace.exp (t • X.val)
  rw [add_smul, Matrix.exp_add_of_commute]
  exact ((Commute.refl X.val).smul_left s).smul_right t

section Metric
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.Frobenius

theorem lieFlow_deriv (X : sunLieAlgebra N) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (lieFlow X s).val) ((lieFlow X t).val * X.val) t := by
  exact hasDerivAt_exp_smul_const X.val t

theorem lieFlow_deriv_zero (X : sunLieAlgebra N) :
    HasDerivAt (fun s : ℝ => (lieFlow X s).val) X.val 0 := by
  simpa only [lieFlow_zero, Submonoid.coe_one, one_mul] using lieFlow_deriv X 0

scoped instance sunMatInner (N : ℕ) : InnerProductSpace ℝ (Mat N) where
  inner X Y := (Xᴴ * Y).trace.re
  norm_sq_eq_re_inner X := by
    change ‖X‖ ^ 2 = (Xᴴ * X).trace.re
    have h := congrArg Complex.re (Matrix.frobenius_norm_sq_eq_trace X)
    rw [Matrix.trace_mul_comm] at h
    have hh : ((‖X‖ ^ 2 : ℝ) : ℂ).re = (Xᴴ * X).trace.re := by
      rw [Complex.ofReal_pow]
      exact h
    simpa only [Complex.ofReal_re] using hh
  conj_inner_symm X Y := by
    change (Yᴴ * X).trace.re = (Xᴴ * Y).trace.re
    have h := congrArg Complex.re (Matrix.trace_conjTranspose (Yᴴ * X))
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_re] using h.symm
  add_left X Y Z := by
    change ((X+Y)ᴴ * Z).trace.re = (Xᴴ * Z).trace.re + (Yᴴ * Z).trace.re
    rw [Matrix.conjTranspose_add, add_mul, Matrix.trace_add, Complex.add_re]
  smul_left X Y t := by
    change ((t • X)ᴴ * Y).trace.re = t * (Xᴴ * Y).trace.re
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul]
    simp

theorem sunMatInner_skew (X Y : Mat N) (hX : Xᴴ = -X) :
    inner ℝ X Y = -(X * Y).trace.re := by
  change (Xᴴ * Y).trace.re = _
  rw [hX, neg_mul, Matrix.trace_neg, Complex.neg_re]

def sunLieBasis (N : ℕ) : OrthonormalBasis (Fin (Module.finrank ℝ (sunLieAlgebra N)))
    ℝ (sunLieAlgebra N) := stdOrthonormalBasis ℝ _

end Metric

end YMMassGap.SUNRigidity
