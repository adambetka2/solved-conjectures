module

public import Conway99.TraceMultiplicity

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Matrix Finset

variable {D : Type*} [Fintype D]

lemma image_projection {U : Type*} [AddCommGroup U] [Module ℚ U] [Module.Finite ℚ U]
    (f : U →ₗ[ℚ] (D → ℚ)) (i : Function.Injective f) :
    ∃ P : Matrix D D ℚ, Pᵀ = P ∧ P * P = P ∧ P.trace = (Module.finrank ℚ U : ℚ) ∧
      ∀ (B : Matrix D D ℚ) (c : ℚ), (∀ u, B *ᵥ f u = c • f u) → B * P = c • P := by
  let b := (Module.finBasis ℚ U).equivFun.symm
  let X := LinearMap.toMatrix' (f.comp b.toLinearMap)
  have ix : Function.Injective X.mulVecLin := by
    intro x y g
    simp only [X, mulVecLin_apply, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap] at g
    exact b.injective (i g)
  have u : IsUnit (Xᵀ * X).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    change Function.Injective (Xᵀ * X).mulVecLin
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self]
    exact LinearMap.ker_eq_bot.mpr ix
  let P := X * (Xᵀ * X)⁻¹ * Xᵀ
  have px : P * X = X := by
    unfold P
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ u, Matrix.mul_one]
  refine ⟨P,?_,?_,?_,?_⟩
  · simp only [P, transpose_mul, transpose_transpose, transpose_nonsing_inv, Matrix.mul_assoc]
  · change P * (X * (Xᵀ * X)⁻¹ * Xᵀ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, px]
  · unfold P
    rw [trace_mul_cycle, Matrix.mul_nonsing_inv _ u, trace_one, Fintype.card_fin]
  intro B c e
  have bx : B * X = c • X := by
    apply Matrix.mulVecLin_injective
    apply LinearMap.ext
    intro v
    rw [mulVecLin_apply, mulVecLin_apply, ← mulVec_mulVec, smul_mulVec]
    simp only [X, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, e]
  unfold P
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, bx, Matrix.smul_mul, Matrix.smul_mul]

lemma weighted_nonneg (B W : Matrix D D ℚ) (p : ∀ x, 0 ≤ x ⬝ᵥ (W *ᵥ x)) :
    0 ≤ (B * W * Bᵀ).trace := by
  refine sum_nonneg fun a _ => ?_
  have e : (B * W * Bᵀ).diag a = B a ⬝ᵥ (W *ᵥ B a) := by
    rw [diag_apply, Matrix.mul_assoc, Matrix.mul_apply]
    refine sum_congr rfl fun b _ => ?_
    congr 1
  rw [e]
  exact p _

lemma weighted_multiplicity {U : Type*} [AddCommGroup U] [Module ℚ U] [Module.Finite ℚ U]
    (B W : Matrix D D ℚ) (c g : ℚ) (s : Wᵀ = W) (p : ∀ x, 0 ≤ x ⬝ᵥ (W *ᵥ x))
    (f : U →ₗ[ℚ] (D → ℚ)) (i : Function.Injective f)
    (e : ∀ u, B *ᵥ f u = c • f u) (w : ∀ u, W *ᵥ f u = g • f u) :
    g * c^2 * (Module.finrank ℚ U : ℚ) ≤ (B * W * Bᵀ).trace := by
  obtain ⟨P,sp,pp,t,m⟩ := image_projection f i
  have bp := m B c e
  have wp := m W g w
  have pw : P * W = g • P := by
    simpa only [transpose_mul, transpose_smul, sp, s] using congrArg transpose wp
  have pb : P * Bᵀ = c • P := by
    simpa only [transpose_mul, transpose_smul, sp] using congrArg transpose bp
  have n := weighted_nonneg (B - c • P) W p
  have x : (B - c • P) * W * (B - c • P)ᵀ = B * W * Bᵀ - (g * c^2) • P := by
    rw [transpose_sub, transpose_smul, sp]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, pw, pb, pp,
      Matrix.mul_assoc B W P, wp, bp, smul_smul]
    module
  rw [x, trace_sub, trace_smul, t, smul_eq_mul] at n
  linarith

end Conway99.Correspondence
