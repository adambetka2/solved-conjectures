module

public import WeakMitter.RayBound

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


def blockSq (s : Block n) (x : Point n) : ℝ := lengthSq (part s x)

variable (s : Block n)

theorem block_sum (x : Point n) : blockSq s x = ∑ i ∈ s, (x i)^2 := by
  simp [blockSq, lengthSq, part, ite_pow]

theorem block_eq (x : Point n) : blockSq s x = 2 * quad s x := by
  rw [block_sum, quad]
  ring

theorem block_nonneg (x : Point n) : 0 ≤ blockSq s x := lengthSq_nonneg _

theorem block_total (x : Point n) : blockSq s x + blockSq sᶜ x = lengthSq x := by
  rw [block_sum, block_sum, Finset.sum_add_sum_compl]
  rfl

theorem block_le (x : Point n) : blockSq s x ≤ lengthSq x := by
  rw [← block_total s]
  exact le_add_of_nonneg_right (block_nonneg sᶜ x)

theorem block_smooth : Smooth (blockSq s) := sq_smooth.comp (part_smooth s)

theorem block_deriv (i : Fin n) (x : Point n) :
    partialDeriv i (blockSq s) x = 2 * part s x i := by
  rw [funext (block_eq s), deriv_const_mul i _ (quad_smooth s), deriv_quad]

theorem lengthSq_zero {x : Point n} (h : lengthSq x = 0) : x = 0 := by
  funext i
  exact sq_eq_zero_iff.mp (le_antisymm ((coord_sq_le x i).trans h.le) (sq_nonneg _))

theorem lengthSq_smul (t : ℝ) (x : Point n) : lengthSq (t • x) = t^2 * lengthSq x := by
  simp [lengthSq, mul_pow, Finset.mul_sum]

theorem part_smul (t : ℝ) (x : Point n) : part s (t • x) = t • part s x := by
  ext i
  by_cases hi : i ∈ s <;> simp [part, hi]

theorem block_smul (t : ℝ) (x : Point n) : blockSq s (t • x) = t^2 * blockSq s x := by
  rw [blockSq, part_smul, lengthSq_smul]
  rfl

theorem block_scale (t : ℝ) (x : Point n) : blockSq s (scale s t x) = t^2 * blockSq s x := by
  rw [blockSq, part_scale, lengthSq_smul]
  rfl

theorem part_other_scale (t : ℝ) (x : Point n) : part s (scale sᶜ t x) = part s x := by
  ext i
  by_cases hi : i ∈ s <;> simp [part, scale, hi]

theorem block_other_scale (t : ℝ) (x : Point n) : blockSq s (scale sᶜ t x) = blockSq s x := by
  unfold blockSq
  rw [part_other_scale]

theorem block_part_other (x : Point n) : blockSq s (part sᶜ x) = 0 := by
  simp [blockSq, lengthSq, part_compl]

theorem normalization {x : Point n} (hx : x ≠ 0) :
    ∃ (r : ℝ) (v : Point n), 0 < r ∧ lengthSq v = 1 ∧ x = r • v := by
  let r := Real.sqrt (lengthSq x)
  have hr : 0 < r := Real.sqrt_pos.mpr
    (lt_of_le_of_ne (lengthSq_nonneg x) (Ne.symm (mt lengthSq_zero hx)))
  refine ⟨r, r⁻¹ • x, hr, ?_, (smul_inv_smul₀ hr.ne' x).symm⟩
  rw [lengthSq_smul, inv_pow, Real.sq_sqrt (lengthSq_nonneg x),
    inv_mul_cancel₀ (mt lengthSq_zero hx)]

theorem width_regular (k l : ℝ) : Regular (fun x _ => k - l * blockSq s x) :=
  contDiff_const.sub (contDiff_const.mul ((block_smooth s).comp contDiff_fst))

theorem width_bracket (k l : ℝ) (A : Phase n) (x p : Point n) :
    poisson (fun x _ => k - l * blockSq s x) A x p = 2 * l * shear s A x p := by
  simp only [poisson, partialDeriv_const, partialDeriv_sub _ contDiff_const
    (contDiff_const.mul (block_smooth s)), deriv_const_mul _ l (block_smooth s),
    block_deriv, zero_mul, zero_sub, neg_mul, neg_neg]
  change _ = 2 * l * dot s x (fun i => dp i A x p)
  rw [← dot_part, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by unfold dp; ring

theorem momentum_bracket (A : Phase n) (x p : Point n) :
    poisson (fun _ q => blockSq s q) A x p = 2 * transport s A x p := by
  simp only [poisson, partialDeriv_const, block_deriv, zero_mul, sub_zero]
  change _ = 2 * dot s p (fun i => dx i A x p)
  rw [← dot_part, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by unfold dx; ring

theorem FiberLinear.shear_vector {A : Phase n} (ha : FiberLinear A) (x p : Point n) :
    shear s A x p = A x (part s x) := by
  rw [ha.expansion, dot_flip, dot]
  simp only [shear, ha.deriv_p]
  exact (dot_part s x (FiberLinear.vector A x)).symm

end WeakMitter
