module

public import Fusion.Geometry.SignalMotion
public import Fusion.Transport.LabelTail
public import Fusion.Transport.CommonReport

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open Flight

theorem flight_law : FlightTarget := by
  intro B P L hp
  obtain ⟨C,hC,hc⟩ := budget_limit B (primitive_smooth B hp.1)
  obtain ⟨D,hD,hd⟩ := dominant_face B.R B.Q B.Θ B.Ω B.K B.l
    B.span B.depth B.guide B.drive B.layer B.pad
  obtain ⟨A,hA,h⟩ := low_exposure B.R B.Q B.Θ B.Ω B.K B.l
    B.span B.depth B.guide B.drive B.layer B.pad
  have hL := hp.2.1
  have hl := B.pad
  let M := C/(B.l^2/2)
  have hm : 0 < M := by unfold M; positivity
  refine ⟨M*D+L*A+C*D,by positivity,?_⟩
  intro c F k θ β ω hb ht _
  have hx := balance_error hb ht hp hC hc
  obtain ⟨hr,hq,hk,ha,hθ,hp'⟩ := hb
  obtain ⟨h₁,h₂⟩ := hd c F k θ 1 β ω hr hq hk ha hθ hp' ht
  have h₃ := h c F k θ 1 β ω hr hq hk ha hθ hp' ht
  refine (mul_le_mul_of_nonneg_left hx ht.2.1).trans ?_
  unfold M
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ C/(B.l^2/2)),
    mul_le_mul_of_nonneg_left h₂ hC.le,mul_le_mul_of_nonneg_left h₃ hL]

theorem smooth_response : SmoothResponseTarget := by
  refine ⟨?_,fun _ _ _ _ hb => sensitivity_range hb⟩
  intro B p hp
  obtain ⟨L,h₁,h₂⟩ := profile_limits B hp
  obtain ⟨C,hC,hc⟩ := flight_law B _ L h₁
  obtain ⟨D,hD,hd⟩ := flight_law B _ L h₂
  have hK := B.layer
  have hΩ := B.drive
  refine ⟨B.Ω*C+B.K^2*D,by positivity,?_⟩
  intro c F k θ β ω hb ht hβ
  exact signal_error hb ht hp (hc c F k θ β ω hb ht hβ) (hd c F k θ β ω hb ht hβ)

end Fusion.Geometry
