module

public import Fusion.Transport.WeightRates

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Gate

variable {S : Cell} {K : Coefficients S} {θ Q x y : ℝ}

def bx (θ Q x y : ℝ) : ℝ := θ * x * (1 - y ^ 2 / Q ^ 2)
def byField (θ Q x y : ℝ) : ℝ := -y⁻¹ - θ * y * (x ^ 2 + Q ^ 2) / Q ^ 2
def bxx (θ Q y : ℝ) : ℝ := θ * (1 - y ^ 2 / Q ^ 2)
def byy (θ Q x y : ℝ) : ℝ := (y ^ 2)⁻¹ - θ * (x ^ 2 + Q ^ 2) / Q ^ 2
def bxy (θ Q x y : ℝ) : ℝ := -2 * θ * x * y / Q ^ 2

def diffusive (θ Q x y : ℝ) : ℝ := bxx θ Q y + byy θ Q x y

theorem crossing_rates (S : Cell) (hθ : 0 ≤ θ) (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q)
    (hy' : y ≠ 0) :
    |x*y| * |bx θ S.Q x y| ≤ S.factor θ * |y| ∧
    |x*y| * |byField θ S.Q x y| ≤ S.factor θ * |x| ∧
    |x*y|^2 * |diffusive θ S.Q x y| ≤ S.factor θ * (x^2 + y^2) := by
  let U := θ * x^2 * (1 - y^2/S.Q^2)
  let V := θ * y^2 * (x^2 + S.Q^2)/S.Q^2
  have hq := S.depth
  have hz : y^2 ≤ S.Q^2 := sq_le_sq.mpr (hy.trans (le_abs_self _))
  have hs : x^2 + y^2 ≤ S.diameterSq :=
    add_le_add (sq_le_sq.mpr (hx.trans (le_abs_self _))) hz
  have hu : 0 ≤ U := mul_nonneg (by positivity)
    (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hz))
  have hv : 0 ≤ V := by unfold V; positivity
  have he : 1 + U + V ≤ S.factor θ := by
    have hu' : U + V = θ * (x^2 + y^2) := by
      unfold U V
      field_simp
      ring
    rw [add_assoc, hu']
    exact add_le_add_right (mul_le_mul_of_nonneg_left hs hθ) _
  have hx₁ : |x * bx θ S.Q x y| ≤ S.factor θ := by
    rw [show x * bx θ S.Q x y = U by unfold bx U; ring, abs_of_nonneg hu]
    linarith
  have hx₂ : |x^2 * bxx θ S.Q y| ≤ S.factor θ := by
    rw [show x^2 * bxx θ S.Q y = U by unfold bxx U; ring, abs_of_nonneg hu]
    linarith
  have hy₁ : |y * byField θ S.Q x y| ≤ S.factor θ := by
    have h : y * byField θ S.Q x y = -1-V := by
      unfold byField V
      field_simp
    rw [h, abs_le]
    constructor <;> linarith
  have hy₂ : |y^2 * byy θ S.Q x y| ≤ S.factor θ := by
    have h : y^2 * byy θ S.Q x y = 1-V := by
      unfold byy V
      field_simp
    rw [h, abs_le]
    constructor <;> linarith
  rw [abs_mul] at hx₁ hx₂ hy₁ hy₂
  rw [abs_mul]
  refine ⟨?_, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hx₁ (abs_nonneg y)]
  · linarith only [mul_le_mul_of_nonneg_right hy₁ (abs_nonneg x)]
  · rw [diffusive, mul_pow, sq_abs, sq_abs]
    rw [abs_of_nonneg (sq_nonneg _)] at hx₂ hy₂
    apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity))
    linarith only [mul_le_mul_of_nonneg_right hx₂ (sq_nonneg y),
      mul_le_mul_of_nonneg_right hy₂ (sq_nonneg x)]

theorem parallel_cancel {r h : ℝ} (hθ : 0 ≤ θ) (hq : 0 < Q) (hy : y ≠ 0)
    (hr : r = 1 / (1 + θ * (x^2 + y^2))) (hh : h = -2 * θ * r^2 * (x^2 - y^2)) :
    r * x^2 * bxx θ Q y + r * y^2 * byy θ Q x y - 2*r*x*y*bxy θ Q x y +
    (r+h)*x*bx θ Q x y + (r-h)*y*byField θ Q x y = 0 := by
  have ht : r * (1 + θ * (x^2 + y^2)) = 1 := by rw [hr]; field_simp
  have e : x * bx θ Q x y - y * byField θ Q x y = 1 + θ * (x^2 + y^2) := by
    unfold bx byField
    field_simp
    ring
  have d : x^2*bxx θ Q y + y^2*byy θ Q x y - 2*x*y*bxy θ Q x y +
      x*bx θ Q x y + y*byField θ Q x y = 2 * θ * (x^2 - y^2) := by
    unfold bxx byy bxy bx byField
    field_simp
    ring
  have hf : h * (1 + θ * (x^2 + y^2)) = -2 * θ * r * (x^2 - y^2) := by
    rw [hh]
    linear_combination (-2 * θ * r * (x^2-y^2)) * ht
  linear_combination r * d + h * e + hf

end Gate

end Fusion.Transport
