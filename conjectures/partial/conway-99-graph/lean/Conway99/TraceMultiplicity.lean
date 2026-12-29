module

public import Conway99.RationalProjector

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Matrix Finset

variable {V : Type*} [Fintype V]

lemma trace_squares (B : Matrix V V ℚ) :
    (B * Bᵀ).trace = ∑ i, ∑ j, (B i j)^2 := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]

lemma trace_squares_nonneg (B : Matrix V V ℚ) : 0 ≤ (B * Bᵀ).trace := by
  rw [trace_squares]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma eq_zero_of_trace_squares {B : Matrix V V ℚ} (e : (B * Bᵀ).trace = 0) : B = 0 := by
  rw [trace_squares] at e
  have n (i : V) (_ : i ∈ univ) : 0 ≤ ∑ j, (B i j)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  ext i j
  have s := (sum_eq_zero_iff_of_nonneg n).mp e i (mem_univ i)
  exact sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp s j (mem_univ j))

lemma multiplicity_bound {U : Type*} [AddCommGroup U] [Module ℚ U] [Module.Finite ℚ U]
    (B : Matrix V V ℚ) (c : ℚ) (f : U →ₗ[ℚ] (V → ℚ)) (i : Function.Injective f)
    (e : ∀ u, B *ᵥ f u = c • f u) :
    c^2 * (Module.finrank ℚ U : ℚ) ≤ ∑ a, ∑ b, (B a b)^2 := by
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
  have bx : B * X = c • X := by
    apply Matrix.mulVecLin_injective
    apply LinearMap.ext
    intro v
    rw [mulVecLin_apply, mulVecLin_apply, ← mulVec_mulVec, smul_mulVec]
    simp only [X, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, e]
  let P := X * (Xᵀ * X)⁻¹ * Xᵀ
  have sp : Pᵀ = P := by
    simp only [P, transpose_mul, transpose_transpose, transpose_nonsing_inv, Matrix.mul_assoc]
  have px : P * X = X := by
    unfold P
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ u, Matrix.mul_one]
  have pp : P * P = P := by
    change P * (X * (Xᵀ * X)⁻¹ * Xᵀ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, px]
  have bp : B * P = c • P := by
    unfold P
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, bx, Matrix.smul_mul, Matrix.smul_mul]
  have pb : P * Bᵀ = c • P := by
    simpa only [transpose_mul, transpose_smul, sp] using congrArg transpose bp
  have t : P.trace = (Module.finrank ℚ U : ℚ) := by
    unfold P
    rw [trace_mul_cycle, Matrix.mul_nonsing_inv _ u, trace_one, Fintype.card_fin]
  have m := trace_squares_nonneg (B - c • P)
  rw [transpose_sub, transpose_smul, sp, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.mul_smul, bp, Matrix.smul_mul, pb, Matrix.smul_mul, Matrix.mul_smul, pp,
    trace_sub, trace_sub, trace_sub, trace_smul, trace_smul, t, trace_squares] at m
  simp only [smul_eq_mul] at m
  linarith

def removeMean (r : Equiv.Perm V) (x : V → ℚ) (a : V) :=
  2 * x a - x (r a) - x (r (r a))

lemma rotation_sum (r : Equiv.Perm V) (x : V → ℚ) :
    (∑ a, (x a + x (r a) + x (r (r a)))) = 3 * ∑ a, x a := by
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp r (fun a => x (r a)), Equiv.sum_comp r x]
  ring

lemma removeMean_sq (r : Equiv.Perm V) (hr : ∀ a, r (r (r a)) = a) (x : V → ℚ) :
    (∑ a, (removeMean r x a)^2) = 6 * ((∑ a, (x a)^2) - ∑ a, x a * x (r a)) := by
  let f (a : V) := (x a)^2 - x a * x (r a)
  have t : ∀ a, (removeMean r x a)^2 + (removeMean r x (r a))^2 +
      (removeMean r x (r (r a)))^2 = 6 * (f a + f (r a) + f (r (r a))) := by
    intro a
    simp only [removeMean, f, hr]
    ring
  have l := sum_congr (s₁ := univ) rfl (fun a _ => t a)
  rw [← mul_sum, rotation_sum r (fun a => (removeMean r x a)^2), rotation_sum r f] at l
  simp only [f, sum_sub_distrib] at l
  linarith

lemma removeMean_dot (r : Equiv.Perm V) (hr : ∀ a, r (r (r a)) = a)
    (x v : V → ℚ) (hv : ∀ a, v a + v (r a) + v (r (r a)) = 0) :
    removeMean r x ⬝ᵥ v = 3 * (x ⬝ᵥ v) := by
  let y (a : V) := (x a + x (r a) + x (r (r a))) * v a
  have z : ∑ a, y a = 0 := by
    have e : (∑ a, (y a + y (r a) + y (r (r a)))) = 0 := by
      apply sum_eq_zero
      intro a _
      simp only [y, hr]
      linear_combination (x a + x (r a) + x (r (r a))) * hv a
    rw [rotation_sum] at e
    linarith
  rw [dotProduct, dotProduct, mul_sum]
  nth_rw 1 [← sub_zero (∑ a, 3 * (x a * v a)), ← z, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by unfold y removeMean; ring

theorem rotation_bound {U : Type*} [AddCommGroup U] [Module ℚ U] [Module.Finite ℚ U]
    (K : Matrix V V ℚ) (r : Equiv.Perm V) (hr : ∀ a, r (r (r a)) = a)
    (p : ∀ a, ∑ b, (K a b)^2 ≤ 1296) (s : ∀ a, -96 ≤ ∑ b, K a b * K a (r b))
    (n : Fintype.card V = 1386)
    (f : U →ₗ[ℚ] (V → ℚ)) (i : Function.Injective f)
    (e : ∀ u, K *ᵥ f u = (306 : ℚ) • f u)
    (t : ∀ u a, f u a + f u (r a) + f u (r (r a)) = 0) :
    Module.finrank ℚ U ≤ 13 := by
  let B : Matrix V V ℚ := Matrix.of fun a => removeMean r (K a)
  have eg (u : U) : B *ᵥ f u = (918 : ℚ) • f u := by
    funext a
    change removeMean r (K a) ⬝ᵥ f u = 918 * f u a
    rw [removeMean_dot r hr _ _ (t u)]
    change 3 * (K *ᵥ f u) a = _
    rw [e, Pi.smul_apply, smul_eq_mul]
    ring
  have sq (a : V) : (∑ j, (B a j)^2) ≤ 8352 := by
    change (∑ j, (removeMean r (K a) j)^2) ≤ _
    rw [removeMean_sq r hr]
    linarith [p a, s a]
  have q := (multiplicity_bound B 918 f i eg).trans (sum_le_sum (s := univ) (fun a _ => sq a))
  rw [sum_const, card_univ, n, nsmul_eq_mul] at q
  by_contra! h
  have b : (14 : ℚ) ≤ Module.finrank ℚ U := by exact_mod_cast h
  norm_num at q
  linarith

end Conway99.Correspondence
