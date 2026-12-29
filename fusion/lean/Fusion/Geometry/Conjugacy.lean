module

public import Fusion.Geometry.Actuator

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Real

namespace Magnet

variable (B : Magnet) (x y : ℝ) (hk : 0 < B.k)

include hk in
theorem sum_sine : sin (B.k * (B.X₀ x y + B.Y₀ x y)) = B.k * (B.X x y + B.Y x y) := by
  unfold X Y bentX bentY bend
  field_simp
  ring

include hk in
theorem cosine_sq : B.h x y ^ 2 = heightSq B.k (B.X x y) (B.Y x y) := by
  unfold h heightSq
  rw [cos_sq', B.sum_sine x y hk, mul_pow]

theorem difference : B.X x y - B.Y x y = B.X₀ x y - B.Y₀ x y := by
  unfold X Y bentX bentY
  ring

include hk in
theorem velocity :
    B.U x y + B.m * B.V x y =
      (B.X x y - B.Y x y + B.h x y * (B.X x y + B.Y x y)) / 2 ∧
    B.V x y - B.m * B.U x y =
      (B.X x y - B.Y x y - B.h x y * (B.X x y + B.Y x y)) / 2 := by
  rw [(B.field_raw x y).1, (B.field_raw x y).2, B.difference]
  have hw : wave B.k (B.X₀ x y + B.Y₀ x y) = B.h x y * (B.X x y + B.Y x y) := by
    rw [wave, mul_assoc, sin_two_mul, B.sum_sine x y hk, h]
    field_simp
  unfold bow
  rw [hw]
  constructor <;> ring

include hk in
theorem velocity_sq :
    (1 + B.m ^ 2) * (B.U x y ^ 2 + B.V x y ^ 2) = normSq B.k (B.X x y) (B.Y x y) := by
  calc
    _ = (B.U x y + B.m * B.V x y) ^ 2 + (B.V x y - B.m * B.U x y) ^ 2 := by ring
    _ = ((B.X x y - B.Y x y) ^ 2 + B.h x y ^ 2 * (B.X x y + B.Y x y) ^ 2) / 2 := by
      rw [(B.velocity x y hk).1, (B.velocity x y hk).2]
      ring
    _ = _ := by rw [B.cosine_sq x y hk]; unfold heightSq normSq; ring

def track (x y : ℝ) (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := f (x + t * B.U x y) (y + t * B.V x y)

theorem origin (f : ℝ → ℝ → ℝ) : B.track x y f 0 = f x y := by simp [track]

theorem raw_speed :
    HasDerivAt (B.track x y B.X₀) (B.U x y + B.m * B.V x y) 0 ∧
    HasDerivAt (B.track x y B.Y₀) (B.V x y - B.m * B.U x y) 0 := by
  have du := ((hasDerivAt_id' (0:ℝ)).mul_const (B.U x y)).const_add x
  have dv := ((hasDerivAt_id' (0:ℝ)).mul_const (B.V x y)).const_add y
  constructor
  · simpa only [one_mul] using! ((((du.add (dv.const_mul B.m)).add_const B.A).add_const
      (B.m * B.Z)).sub_const B.u)
  · simpa only [one_mul] using! ((((dv.sub (du.const_mul B.m)).add_const
      (B.m * (B.A - 0))).sub_const B.Z).add_const B.u)

include hk in
theorem sum_speed :
    HasDerivAt (B.track x y B.X₀ + B.track x y B.Y₀) (B.X x y - B.Y x y) 0 := by
  have hr := B.raw_speed x y
  have ht := hr.1.add hr.2
  rw [(B.velocity x y hk).1, (B.velocity x y hk).2] at ht
  convert ht using 1
  ring

include hk in
theorem height_speed :
    HasDerivAt (B.track x y B.h) (-(B.k ^ 2) * (B.X x y ^ 2 - B.Y x y ^ 2)) 0 := by
  have ht := ((B.sum_speed x y hk).const_mul B.k).cos
  simp only [Pi.add_apply, origin, B.sum_sine x y hk] at ht
  convert ht using 1
  · rfl
  · ring

include hk in
theorem speed :
    HasDerivAt (B.track x y B.X) (B.h x y * B.X x y) 0 ∧
    HasDerivAt (B.track x y B.Y) (-B.h x y * B.Y x y) 0 := by
  have hr := B.raw_speed x y
  have ht := B.sum_speed x y hk
  have hb := (((ht.const_mul B.k).sin.div_const B.k).sub ht).div_const 2
  simp only [Pi.add_apply, origin] at hb
  rw [(B.velocity x y hk).1, (B.velocity x y hk).2] at hr
  constructor
  · convert hr.1.add hb using 1
    · rfl
    · unfold h
      field_simp
      ring
  · convert hr.2.add hb using 1
    · rfl
    · unfold h
      field_simp
      ring

end Magnet

theorem magnet_response : MagnetTarget := by
  intro B hk
  refine ⟨drive_length B.m, by ring, ?_⟩
  intro x y
  obtain ⟨hu,hv,hd⟩ := B.changes x y
  obtain ⟨h₁,h₂⟩ := B.curl x y hk
  obtain ⟨hx,hy⟩ := B.speed x y hk
  exact ⟨hu,hv,hd,h₁,h₂,B.sum_raw x y,hx.deriv,hy.deriv,B.cosine_sq x y hk,B.velocity_sq x y hk⟩

end Fusion.Geometry
