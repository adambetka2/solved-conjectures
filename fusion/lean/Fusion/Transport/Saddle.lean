module

public import Fusion.Transport.Exposure

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

variable {a x r v h δ χ V B : ℝ}

theorem angle_smooth (a : ℝ) : ContDiff ℝ 2 (angle a) :=
  (contDiff_id.div_const a).arsinh

theorem angle_derivative (ha : 0 < a) (x : ℝ) :
    HasDerivAt (angle a) (√(a ^ 2 + x ^ 2))⁻¹ x := by
  have hh := ((hasDerivAt_id' x).div_const a).arsinh
  unfold angle
  convert hh using 1
  rw [smul_eq_mul, show 1 + (x / a) ^ 2 = (a ^ 2 + x ^ 2) / a ^ 2 by field_simp,
    sqrt_div (by positivity), sqrt_sq ha.le]
  field_simp

theorem angle_second (ha : 0 < a) (x : ℝ) :
    HasDerivAt (deriv (angle a)) (-x / (√(a ^ 2 + x ^ 2)) ^ 3) x := by
  have he : deriv (angle a) = fun t => (√(a ^ 2 + t ^ 2))⁻¹ :=
    funext fun _ => (angle_derivative ha _).deriv
  rw [he]
  have h₁ : HasDerivAt (fun t => a ^ 2 + t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add (a ^ 2)
  have h₂ : 0 < a ^ 2 + x ^ 2 := by positivity
  convert (h₁.sqrt h₂.ne').inv (sqrt_pos_of_pos h₂).ne' using 1
  field_simp

theorem projected_angle (ha : 0 < a) (r h v x : ℝ) :
    projected a r h v x (angle a) =
      ((r - 1) * (a ^ 2 / (a ^ 2 + x ^ 2)) + h) * (x / √(a ^ 2 + x ^ 2)) +
        v / √(a ^ 2 + x ^ 2) := by
  rw [projected, (angle_derivative ha x).deriv, (angle_second ha x).deriv]
  have hp : 0 < a ^ 2 + x ^ 2 := by positivity
  have hq := sqrt_pos_of_pos hp
  field_simp
  ring_nf
  simp only [sq_sqrt hp.le]
  ring

theorem projected_square (ha : 0 < a) (r h v x : ℝ) :
    projected a r h v x (fun t => (angle a t) ^ 2) =
      2 * angle a x * projected a r h v x (angle a) +
        2 * ((a ^ 2 + r * x ^ 2) / (a ^ 2 + x ^ 2)) := by
  have he : deriv (fun t => (angle a t) ^ 2) = fun t => 2 * angle a t * deriv (angle a) t := by
    ext t
    have hh := angle_derivative ha t
    simpa only [hh.deriv, Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hh.fun_pow 2).deriv
  have hj := (angle_derivative ha x).const_mul 2
  have hk := (hj.fun_mul (angle_second ha x)).deriv
  rw [projected, projected, he, hk]
  simp only [(angle_derivative ha x).deriv, (angle_second ha x).deriv]
  have hp : 0 < a ^ 2 + x ^ 2 := by positivity
  have hq := sqrt_pos_of_pos hp
  rw [show (a ^ 2 + r * x ^ 2) / (a ^ 2 + x ^ 2) =
    (a ^ 2 + r * x ^ 2) * (√(a ^ 2 + x ^ 2))⁻¹ ^ 2 by rw [inv_pow, sq_sqrt hp.le, div_eq_mul_inv]]
  ring

theorem projected_bound (ha : 0 < a) (hr : r ≤ 1) (h v x : ℝ) :
    |projected a r h v x (angle a)| ≤ 1 - r + |h| + |v| / a := by
  have hp : 0 < a ^ 2 + x ^ 2 := by positivity
  have hq := sqrt_pos_of_pos hp
  have h₁ : |x / √(a ^ 2 + x ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hq, div_le_one hq]
    exact abs_le_sqrt (by nlinarith)
  have h₂ : |a ^ 2 / (a ^ 2 + x ^ 2)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ a ^ 2 / (a ^ 2 + x ^ 2)), div_le_one hp]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [projected_angle ha]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) h₁).trans ((abs_add_le _ _).trans
      (add_le_add_left ?_ _))
    rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hr), neg_sub]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hr) h₂
  · rw [abs_div, abs_of_pos hq]
    exact div_le_div_of_nonneg_left (abs_nonneg v) ha
      (le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))

theorem angle_diffusivity (ha : 0 < a) (hr : r ≤ 1) (x : ℝ) :
    r ≤ (a ^ 2 + r * x ^ 2) / (a ^ 2 + x ^ 2) ∧
    (a ^ 2 + r * x ^ 2) / (a ^ 2 + x ^ 2) ≤ 1 := by
  have hp : 0 < a ^ 2 + x ^ 2 := by positivity
  rw [le_div_iff₀ hp, div_le_one hp]
  constructor <;> nlinarith [mul_le_of_le_one_left (sq_nonneg a) hr,
    mul_le_of_le_one_left (sq_nonneg x) hr]

theorem projected_square_bounds (ha : 0 < a) (hr : r ≤ 1) (hδ : 1 - r ≤ δ)
    (hx : |x| ≤ B) (hη : |projected a r h v x (angle a)| ≤ V) :
    2 * (1 - δ - angle a B * V) ≤ projected a r h v x (fun t => angle a t ^ 2) ∧
    projected a r h v x (fun t => angle a t ^ 2) ≤ 2 * (1 + angle a B * V) := by
  have hN := angle_bound ha hx
  have hJ : |angle a x * projected a r h v x (angle a)| ≤ angle a B * V := by
    rw [abs_mul]
    exact mul_le_mul hN hη (abs_nonneg _) ((abs_nonneg _).trans hN)
  have hU := abs_le.mp hJ
  have hD := angle_diffusivity ha hr x
  rw [projected_square ha]
  constructor <;> linarith

theorem projected_raw (a r h v x : ℝ) :
    projected a r h v x (fun t => t ^ 2) =
      2 * a ^ 2 + 4 * r * x ^ 2 + 2 * h * x ^ 2 + 2 * x * v := by
  have h₁ : deriv (fun t : ℝ => t ^ 2) = fun t => 2 * t := by
    ext z
    simp
  rw [projected, h₁, ((hasDerivAt_id' x).const_mul 2).deriv]
  ring

theorem projected_cosh (ha : 0 < a) (r h v x k : ℝ) :
    projected a r h v x (fun t => cosh (k * angle a t)) =
      k * sinh (k * angle a x) * projected a r h v x (angle a) +
        k ^ 2 * cosh (k * angle a x) * ((a ^ 2 + r * x ^ 2) / (a ^ 2 + x ^ 2)) := by
  have he : deriv (fun t => cosh (k * angle a t)) =
      fun t => k * sinh (k * angle a t) * deriv (angle a) t := by
    ext t
    rw [((angle_derivative ha t).const_mul k).cosh.deriv, (angle_derivative ha t).deriv]
    ring
  have hj := (((angle_derivative ha x).const_mul k).sinh.const_mul k).fun_mul (angle_second ha x)
  rw [projected, projected, he, hj.deriv]
  simp only [(angle_derivative ha x).deriv, (angle_second ha x).deriv]
  rw [show (a ^ 2 + r * x ^ 2) / (a ^ 2 + x ^ 2) =
    (a ^ 2 + r * x ^ 2) * (√(a ^ 2 + x ^ 2))⁻¹ ^ 2 by
      rw [inv_pow, sq_sqrt (by positivity), div_eq_mul_inv]]
  ring

theorem cosh_growth {k : ℝ} (ha : 0 < a) (hr : 1 - δ ≤ r) (hr' : r ≤ 1) (hk : 0 < k)
    (hη : |projected a r h v x (angle a)| ≤ V) (hg : V < (1 - δ) * k) :
    k * ((1 - δ) * k - V) ≤ projected a r h v x (fun t => cosh (k * angle a t)) := by
  let y := k * angle a x
  have hD := hr.trans (angle_diffusivity ha hr' x).1
  have hl : |sinh y * projected a r h v x (angle a)| ≤ cosh y * V := by
    rw [abs_mul]
    exact mul_le_mul (abs_sinh_lt_cosh _).le hη (abs_nonneg _) (cosh_pos _).le
  have hp := mul_le_mul_of_nonneg_left (abs_le.mp hl).1 hk.le
  have hd := mul_le_mul_of_nonneg_left hD (mul_nonneg (sq_nonneg k) (cosh_pos y).le)
  have hc := le_mul_of_one_le_right (mul_pos hk (sub_pos.mpr hg)).le (one_le_cosh y)
  rw [projected_cosh ha]
  unfold y at hp hd hc
  linarith only [hp, hd, hc]

end Fusion.Transport
