module

public import Fusion.Geometry.DrivenOperator

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Real Transport

namespace Drive

variable {D : Drive} {c : Cell} {e : ℝ} (E : ElectricField)

theorem polarity {e : ℝ} (he : |e| = 1) : e^2 = 1 := by
  rw [← sq_abs, he, one_pow]

theorem speed_bound (D : Drive) (he : |e| = 1) (x y : ℝ) :
    let p := D.velocity e E x y
    let a := E x y
    p.1 ^ 2 + p.2 ^ 2 ≤ D.scale ^ 2 * (a.1 ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2) := by
  intro p a
  let U := D.B.U x y
  let V := D.B.V x y
  let L := D.ℓ
  let W := (a.1 ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2)
  let r := e * D.C / (D.κ * D.G * D.norm x y)
  have hc : (L * a.2.1 - V * a.2.2)^2 + (U * a.2.2 - L * a.1)^2 ≤ D.norm x y * W := by
    change _ ≤ (U^2+V^2+L^2)*_
    unfold W
    linear_combination sq_nonneg (U*a.1+V*a.2.1+L*a.2.2) + sq_nonneg (V*a.1-U*a.2.1)
  have hr : r ^ 2 * D.norm x y ≤ D.scale ^ 2 := by
    have h₁ := D.conduction
    have h₂ := D.gradient
    have h₃ := D.length
    have h₄ := D.norm_pos x y
    unfold r scale
    rw [div_pow,mul_pow,polarity he,one_mul]
    field_simp
    unfold norm
    nlinarith [sq_nonneg (D.B.U x y),sq_nonneg (D.B.V x y)]
  calc
    _ = r ^ 2 * ((L * a.2.1 - V * a.2.2)^2 + (U * a.2.2 - L * a.1)^2) := by
      change (r * _)^2 + (r * _)^2 = _
      rw [mul_pow,mul_pow,← mul_add]
    _ ≤ r ^ 2 * (D.norm x y * W) := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ ≤ _ := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right hr (by unfold W; positivity)

theorem nearby (h : D.valid c) (he : |e| = 1) {E' : ElectricField} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hd : D.near c E E' ρ) :
    Island.limited (D.flow c e E - D.flow c e E') (D.scale * √D.metric * ρ) := by
  have hp := D.scale_pos
  have hm := D.metric_pos
  refine ⟨by positivity,?_⟩
  intro z
  let x := D.B.backX z.1 z.2
  let y := D.B.backY z.1 z.2
  have hu : D.velocity e E x y - D.velocity e E' x y = D.velocity e (E-E') x y := by
    ext <;> simp only [velocity,Pi.sub_apply,Prod.fst_sub,Prod.snd_sub] <;> ring
  have hc := D.B.chart_norm x y (D.velocity e (E-E') x y)
  have ht := D.speed_bound (E-E') he x y
  have hb : (D.flow c e E - D.flow c e E') z =
      D.B.chartRate x y (D.velocity e (E-E') x y) := by
    rw [Pi.sub_apply, coordinates h, coordinates h, Magnet.chart_sub]
    exact congrArg (D.B.chartRate x y) hu
  rw [hb]
  refine hc.trans ?_
  have hu' := mul_le_mul_of_nonneg_left (ht.trans
    (mul_le_mul_of_nonneg_left (hd z) (sq_nonneg D.scale))) hm.le
  refine hu'.trans_eq ?_
  rw [mul_pow,mul_pow,sq_sqrt hm.le]
  ring

end Drive

theorem electric_transport : ElectricTarget := by
  intro D c e h he E
  exact ⟨fun _ ha hc _ hf => Drive.driven E h e ha hc hf,
    Drive.current_component E h e,fun _ _ hρ hd => Drive.nearby E h he hρ hd⟩

end Fusion.Geometry
