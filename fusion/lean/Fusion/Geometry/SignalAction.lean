module

public import Fusion.Geometry.SignalProfiles

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Flight

open Set Real Transport Island

open MeasureTheory CellTest Gate Filter Topology

variable {B : FlightBox} {P : PathProfile} {c : Cell} {F : Flux c}
    {k θ β ω x y L : ℝ} {u : Test} {p : ℝ → ℝ}

theorem radius_path {R x : ℝ} (hr : 0 < R) (hx : x ≠ 0) (y : ℝ) :
    path R (fun z => z.1^2+z.2^2) x y = (R^2-x^2)*(1+y^2/R^2)/2 := by
  let f (t : ℝ) := (y*exp (-t))^2 + (x*exp t)^2
  have hc : Continuous f := by unfold f; fun_prop
  have h := straight_integral hr hx 1 y
  simp only [one_mul] at h
  rw [intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one,crossing] at h
  simp only [path,log_abs,add_comm ((x*exp _)^2) ((y*exp _)^2)]
  rw [add_left_cancel h]
  field_simp
  ring

theorem electric_action (hb : B.contains c k θ) (p : ℝ → ℝ) :
    action c k (electricPart p (k,θ)) = sensitivity c k p := by
  apply input_congr hb
  intro x y hx _ _ _
  have hx' := (B.pad.trans_le hx).ne'
  have hi := radius_path c.span hx' y
  simp only [path,electricPart,flow_label] at hi ⊢
  rw [intervalIntegral.integral_mul_const,hi]
  ring

theorem thermal_action (hb : B.contains c k θ) (p : ℝ → ℝ) :
    action c k (thermalPart p (k,θ)) = bias c k θ p := by
  apply input_congr hb
  intro x y hx hx' hy hy'
  have hu := B.pad.trans_le hx
  have hv := B.pad.trans_le hy
  have hx₀ : |x| ≤ c.R := by rw [hb.1,abs_of_pos hu]; linarith [B.pad]
  have hy₀ : |y| ≤ c.Q := by rw [hb.2.1,abs_of_pos hv]; linarith [B.pad]
  unfold path
  rw [log_abs]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (log_distance hx₀ hu.ne')] at ht
  obtain ⟨hb',ha'⟩ := orbit_inside c.span hy₀ hu.ne' ht
  have h := hb.2.2.2.1
  dsimp only [thermalPart]
  rw [weight_actual h.1.le h.2.1 ha' hb']

theorem wedge (hr : 0 < B.R) (hx : B.l ≤ x) (hx' : x+B.l ≤ B.R)
    (hy : B.l ≤ y) (hy' : y+B.l ≤ B.Q) :
    B.R*B.l/2 ≤ (B.R^2-x^2)*(1+y^2/B.R^2)/2 ∧
      (B.R^2-x^2)*(1+y^2/B.R^2)/2 ≤ (B.R^2+B.Q^2)/2 := by
  have hl := B.pad
  have h₀ : B.R*B.l ≤ B.R^2-x^2 := by
    linarith only [mul_le_mul_of_nonneg_left hx' hr.le,
      mul_le_mul_of_nonneg_left (show x ≤ B.R by linarith) (hl.trans_le hx).le]
  have h₁ : B.R^2*(1+y^2/B.R^2) = B.R^2+y^2 := by field_simp
  have hu := mul_le_mul_of_nonneg_right (sub_le_self (B.R^2) (sq_nonneg x))
    (show 0 ≤ 1+y^2/B.R^2 by positivity)
  have he := le_mul_of_one_le_right ((mul_pos hr hl).le.trans h₀)
    (show 1 ≤ 1+y^2/B.R^2 from le_add_of_nonneg_right (by positivity))
  rw [h₁] at hu
  constructor
  · linarith
  linarith only [hu,pow_le_pow_left₀ (hl.trans_le hy).le (show y ≤ B.Q by linarith) 2]

theorem sensitivity_range (hb : B.contains c k θ) :
    B.R*B.l/2 ≤ sensitivity c k id ∧ sensitivity c k id ≤ (B.R^2+B.Q^2)/2 := by
  let f (z : ℝ × ℝ) := (B.R^2-z.1^2)*(1+z.2^2/B.R^2)/2
  let g (x : ℝ) := f (bentX k x (c.sourceY x),bentY k x (c.sourceY x))
  have hg : Continuous g := (show Continuous f by unfold f; fun_prop).comp (c.bent_continuous k)
  have he (x : ℝ) (hx : |x-c.d| ≤ c.w+c.b) :
      B.R*B.l/2 ≤ g x ∧ g x ≤ (B.R^2+B.Q^2)/2 := by
    obtain ⟨hp,hq,hr,ht⟩ := hb.2.2.2.2.2 x hx
    exact wedge B.span hp (hq.trans_eq hb.1) hr (ht.trans_eq hb.2.1)
  have hh : sensitivity c k id = c.incident g := by
    simp [sensitivity,bentInput,hb.1,g,f]
  rw [hh]
  refine ⟨c.incident_floor hg (fun x hx => (he x hx).1),?_⟩
  exact (c.incident_compare hg continuous_const (fun x hx => (he x hx).2)).trans_eq (c.incident_const _)

end Fusion.Geometry.Flight
