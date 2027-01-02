module

public import WeakMitter.Cylinder

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


theorem cost_square (D a : ℝ) : - D^2 * a^2 ≤ 1 - D * a := by
  linarith [sq_nonneg (D * a - 1 / 2)]

def radialConstant (s : Block n) : ℝ := 25 + 4 * (s.card : ℝ)

def sideConstant (s : Block n) (B : ℝ) : ℝ :=
  1 + 2 * (sᶜ.card : ℝ) + 4 * B

namespace Cylinder

variable (C : Cylinder n) {x : Point n}

theorem radial_cost (hx : x ∈ C.region) {v : Point n} (hv : dot C.s x v = 0) :
    -(radialConstant C.s)^2 * C.R^2 * C.radial x^2 ≤ cost v C.radial x := by
  let r : ℝ := C.s.card
  let D := radialConstant C.s
  let f := C.radial x
  let l := C.factor
  have hp : 0 < l := C.factor_pos
  have hl : l ≤ C.R^2 := C.factor_le.trans (one_le_pow₀ C.large)
  have he : f = 1 - C.level x ^ 2 := rfl
  have hf : 0 ≤ f := hx.1
  have hu : C.level x ≤ 1 := by nlinarith
  obtain ⟨hl₀, hl₁, _⟩ := C.region_bounds hx
  have hk : 1 ≤ l * blockSq C.s x := by
    exact C.factor_cancel.ge.trans (mul_le_mul_of_nonneg_left hl₀ hp.le)
  have hk' : l * blockSq C.s x ≤ 3 := by
    have H := mul_le_mul_of_nonneg_left hl₁ hp.le
    have hE : l * C.R^2 = 1 := C.factor_cancel
    linarith
  have h₀ : l * (1 - f) ≤ pairing C.radial C.radial x := by
    rw [radial, bend_pair C.smooth_level, C.level_shape.pair]
    have h := mul_le_mul_of_nonneg_left hk (mul_nonneg hp.le (sq_nonneg (C.level x)))
    rw [he]
    change _ ≤ 4 * C.level x ^ 2 * ((2 * l)^2 * blockSq C.s x)
    linarith [mul_nonneg hp.le (sq_nonneg (C.level x))]
  have h₁ : -(24 + 4 * r) * l ≤ laplacian C.radial x - 2 * dirDeriv v C.radial x := by
    rw [radial, bend_lap C.smooth_level, bend_direction C.smooth_level, C.level_shape.direction,
      C.level_shape.pair, C.level_shape.lap, hv]
    have h₂ := mul_le_mul_of_nonneg_left hk' hp.le
    have hr : 0 ≤ r := Nat.cast_nonneg _
    have h₃ := mul_le_mul_of_nonneg_right hu (mul_nonneg hp.le hr)
    change _ ≤ -(2 * ((2*l)^2 * blockSq C.s x) + 2 * C.level x * (2*l*r)) -
      2 * (-(2 * C.level x) * (2*l * 0))
    linarith
  calc
    _ ≤ l * (-D^2 * f^2) := by
      change -D^2 * C.R^2 * f^2 ≤ _
      linarith [mul_le_mul_of_nonneg_right hl (mul_nonneg (sq_nonneg D) (sq_nonneg f))]
    _ ≤ l * (1 - D * f) := mul_le_mul_of_nonneg_left (cost_square D f) hp.le
    _ = l * (1 - f) + f * (-(24 + 4 * r) * l) := by unfold D radialConstant r; ring
    _ ≤ _ := add_le_add h₀ (mul_le_mul_of_nonneg_left h₁ hf)

theorem side_cost (hx : x ∈ C.region) {B : ℝ} {v : Point n}
    (hv : |dot C.sᶜ x v| ≤ B * C.R) :
    -(sideConstant C.s B)^2 * C.R^2 * C.side x^2 ≤ cost v C.side x := by
  let D := sideConstant C.s B
  let m : ℝ := C.sᶜ.card
  let f := C.side x
  have hf : 0 ≤ f := hx.2
  have ht : 1 - f ≤ pairing C.side C.side x := by
    rw [C.side_shape.pair]
    unfold f side
    linarith [block_nonneg C.sᶜ x]
  have hs : 1 - D * C.R ≤ laplacian C.side x - 2 * dirDeriv v C.side x := by
    rw [C.side_shape.lap, C.side_shape.direction]
    have he := (neg_le_abs _).trans hv
    have hm : 0 ≤ m := Nat.cast_nonneg _
    unfold D sideConstant
    unfold m at *
    linarith [C.large, mul_le_mul_of_nonneg_right C.large hm]
  calc
    _ = -(D * C.R)^2 * f^2 := by change -D^2 * C.R^2 * f^2 = _; ring
    _ ≤ 1 - D * C.R * f := cost_square _ _
    _ = 1 - f + f * (1 - D * C.R) := by ring
    _ ≤ _ := add_le_add ht (mul_le_mul_of_nonneg_left hs hf)

theorem potential_upper (S : Model n m) {B : ℝ} (hx : x ∈ C.region) (hp : 0 < C.test x)
    (had : S.adjoint C.s C.test x ≤ 0) (ho : |(S.outward C.s S.L).val x| ≤ B * C.R) :
    S.killing C.s x ≤ ((radialConstant C.s)^2 + (sideConstant C.s B)^2) * C.R^2 := by
  have h₀ := C.radial_cost hx (S.drift_tangent C.s x)
  rw [← S.drift_outward] at ho
  have h₁ := C.side_cost hx ho
  unfold test at had
  rw [S.product_adjoint C.s C.smooth_radial C.smooth_side (C.orthogonal x)] at had
  apply le_of_mul_le_mul_right _ hp
  unfold test
  linarith [mul_le_mul_of_nonneg_right h₀ (sq_nonneg (C.side x)),
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg (C.radial x))]

end Cylinder

end WeakMitter
