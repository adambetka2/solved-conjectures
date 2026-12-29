module

public import Fusion.Geometry.Magnet
public import Fusion.Geometry.Metric

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Real

theorem drive_length (m : ℝ) : adjoint m ^ 2 + gain m ^ 2 = 2 / (1 + m ^ 2) := by
  unfold adjoint gain
  field_simp
  ring

theorem wave_rate {k : ℝ} (hk : 0 < k) (t : ℝ) :
    HasDerivAt (wave k) (cos (2 * k * t)) t := by
  convert (((hasDerivAt_id' t).const_mul (2 * k)).sin.div_const (2 * k)) using 1
  · rfl
  · field_simp

theorem bow_rate {k : ℝ} (hk : 0 < k) (t : ℝ) :
    HasDerivAt (bow k) ((cos (2 * k * t) - 1) / 2) t :=
  ((wave_rate hk t).sub (hasDerivAt_id' t)).div_const 2

namespace Magnet

variable (B : Magnet) (x y : ℝ)

theorem changes :
    B.U x y = ({B with u := 0} : Magnet).U x y - adjoint B.m * B.u ∧
    B.V x y = ({B with u := 0} : Magnet).V x y - gain B.m * B.u ∧
    (B.U x y - ({B with u := 0} : Magnet).U x y) ^ 2 +
      (B.V x y - ({B with u := 0} : Magnet).V x y) ^ 2 = 2 * B.u ^ 2 / (1 + B.m ^ 2) := by
  simp only [U, V, normalField, mul_zero, sub_zero]
  refine ⟨by ring, by ring, ?_⟩
  linear_combination B.u ^ 2 * drive_length B.m

theorem sum_raw : B.X₀ x y + B.Y₀ x y = spanPhase B.m x y + phase B.m B.A B.Z := by
  unfold X₀ Y₀ coordinate stable spanPhase phase
  ring

theorem field_raw :
    B.U x y + B.m * B.V x y = B.X₀ x y + bow B.k (B.X₀ x y + B.Y₀ x y) ∧
    B.V x y - B.m * B.U x y = -B.Y₀ x y - bow B.k (B.X₀ x y + B.Y₀ x y) := by
  rw [B.sum_raw]
  obtain ⟨hn,ht,_⟩ := magnetic_chart.1 B.m B.A B.Z 0 x y 1 one_pos
  have he : B.X₀ x y = coordinate B.m B.A B.Z 0 x y - B.u := by simp [X₀, coordinate]
  have h₁ : gain B.m - B.m * adjoint B.m = 1 := by unfold gain adjoint; field_simp; ring
  have h₂ : adjoint B.m + B.m * gain B.m = 1 := by unfold gain adjoint; field_simp; ring
  have h₃ : normalField B.m B.A (adjoint B.m * B.u) x y =
      normalField B.m B.A 0 x y - adjoint B.m * B.u := by simp [normalField]
  rw [he, U, V, h₃, Y₀]
  constructor
  · linear_combination hn + bow B.k (spanPhase B.m x y + phase B.m B.A B.Z) * h₁ - B.u * h₂
  · linear_combination ht - B.u * h₁ - bow B.k (spanPhase B.m x y + phase B.m B.A B.Z) * h₂

theorem curl (hk : 0 < B.k) :
    deriv (fun r => B.U r y) x + deriv (B.V x) y = 0 ∧
    deriv (fun r => B.V r y) x - deriv (B.U x) y =
      1 - cos (2 * B.k * (spanPhase B.m x y + phase B.m B.A B.Z)) := by
  let v := spanPhase B.m x y + phase B.m B.A B.Z
  let c := (cos (2 * B.k * v) - 1) / 2
  have dx : HasDerivAt (fun r => spanPhase B.m r y + phase B.m B.A B.Z) (1 - B.m) x := by
    simpa only [mul_one] using! ((((hasDerivAt_id' x).const_mul (1 - B.m)).add_const
      ((1 + B.m) * y)).add_const (phase B.m B.A B.Z))
  have dy : HasDerivAt (fun r => spanPhase B.m x r + phase B.m B.A B.Z) (1 + B.m) y := by
    simpa only [mul_one] using! ((((hasDerivAt_id' y).const_mul (1 + B.m)).const_add
      ((1 - B.m) * x)).add_const (phase B.m B.A B.Z))
  have bx := (bow_rate hk v).comp x dx
  have by' := (bow_rate hk v).comp y dy
  have dux : HasDerivAt (fun r => B.U r y) (axial B.m + gain B.m * (c * (1 - B.m))) x := by
    simpa only [mul_one] using! ((((((hasDerivAt_id' x).const_mul (axial B.m)).add_const
      (shear B.m * y)).add_const B.A).sub_const (adjoint B.m * B.u)).add (bx.const_mul (gain B.m)))
  have dvy : HasDerivAt (B.V x) (-axial B.m - adjoint B.m * (c * (1 + B.m))) y := by
    simpa only [mul_one] using! ((((((hasDerivAt_id' y).const_mul (axial B.m)).const_sub
      (shear B.m * x)).add_const B.Z).sub_const (gain B.m * B.u)).sub (by'.const_mul (adjoint B.m)))
  have dvx : HasDerivAt (fun r => B.V r y) (shear B.m - adjoint B.m * (c * (1 - B.m))) x := by
    simpa only [mul_one] using! ((((((hasDerivAt_id' x).const_mul (shear B.m)).sub_const
      (axial B.m * y)).add_const B.Z).sub_const (gain B.m * B.u)).sub (bx.const_mul (adjoint B.m)))
  have duy : HasDerivAt (B.U x) (shear B.m + gain B.m * (c * (1 + B.m))) y := by
    simpa only [mul_one] using! ((((((hasDerivAt_id' y).const_mul (shear B.m)).const_add
      (axial B.m * x)).add_const B.A).sub_const (adjoint B.m * B.u)).add (by'.const_mul (gain B.m)))
  rw [dux.deriv, dvy.deriv, dvx.deriv, duy.deriv]
  unfold gain adjoint c v
  constructor <;> field_simp <;> ring

end Magnet

end Fusion.Geometry
