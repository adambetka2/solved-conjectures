module

public import Fusion.Geometry.FlightWindow
public import Fusion.Geometry.DrivenOperator

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Flight

open Set Real Transport Island

open MeasureTheory CellTest Gate Filter Topology

variable {B : FlightBox} {P : PathProfile} {c : Cell} {F : Flux c}
    {k θ β ω x y L : ℝ} {u : Test}

theorem displaced (hu : ContDiff ℝ 2 u) (hy : |y| ≤ B.Q) :
    deriv (orbit x y (primitive B u)) 0 = -window B x y * u (x,y) := by
  have hw (t : ℝ) : window B (x*exp t) (y*exp (-t)) = window B x y := by
    rw [window,flow_label,window]
  rcases le_total (x*y) (B.l^2/4) with h|h
  · have hh : orbit x y (primitive B u) = fun _ => 0 := by
      funext t
      simp only [orbit,primitive,hw,window_shut h,zero_mul]
    simp [hh,window_shut h]
  obtain ⟨hx,ht⟩ := terminal_near hy h
  have hs : Tendsto (fun t => x*exp t) (𝓝 0) (𝓝 x) := by
    simpa only [exp_zero,mul_one] using (flow_left x 0).continuousAt.tendsto
  have h₁ : orbit x y (primitive B u) =ᶠ[𝓝 0]
      (fun t => window B x y * ∫ s in t..(log B.R-log x), orbit x y u s) := by
    filter_upwards [ht.comp_tendsto hs] with t he
    change terminal B (x*exp t) = log B.R-log (x*exp t) at he
    change primitive B u (x*exp t,y*exp (-t)) = _
    have h₂ : orbit (x*exp t) (y*exp (-t)) u = fun s => orbit x y u (t+s) := by
      funext s
      simp only [orbit,mul_assoc,← exp_add,neg_add]
    rw [primitive,hw,he,h₂,log_mul hx (exp_pos _).ne',log_exp,
      intervalIntegral.integral_comp_add_left,add_zero,show t+(log B.R-(log x+t)) = log B.R-log x by ring]
  have hc := (orbit_smooth hu x y).continuous
  have hd := intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable (0:ℝ) (log B.R-log x))
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [h₁.deriv_eq,(hd.const_mul _).deriv]
  simp [orbit]

theorem orbit_slope (hu : ContDiff ℝ 2 u) (x y : ℝ) :
    fderiv ℝ u (x,y) (x,-y) = deriv (orbit x y u) 0 := by
  have ht := (flow_left x 0).prodMk (flow_right y 0)
  simp only [exp_zero,neg_zero,mul_one] at ht
  exact ((hu.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt_of_eq 0 ht
    (by simp)).deriv.symm

theorem slice_test (hp : ContDiff ℝ 2 (Function.uncurry P)) (p : ℝ × ℝ) :
    ContDiff ℝ 2 (P p) := by
  have ht : ContDiff ℝ 2 (fun z : ℝ × ℝ => (p,z)) := contDiff_const.prodMk contDiff_id
  exact hp.comp ht

theorem primitive_test (B : FlightBox) (hu : ContDiff ℝ 2 u) : ContDiff ℝ 2 (primitive B u) := by
  have hh : ContDiff ℝ 2 (Function.uncurry (fun _ : ℝ × ℝ => u)) := hu.comp contDiff_snd
  exact slice_test (primitive_smooth B hh) (0,0)

theorem transport_rate (hb : B.contains c k θ) (hu : ContDiff ℝ 2 u) (β ω : ℝ) (z : Rect c) :
    moving k θ (swirl c k θ 1 β ω) (primitive B u) z =
      moving k θ (swirl c k θ 1 0 ω) (primitive B u) z -
        β*window B z.1 z.2*(Island.gain k θ z.1 z.2*u (point z)) := by
  have hh := primitive_test B hu
  have hd := hh.differentiable (by decide)
  have he : swirl c k θ 1 β ω z = swirl c k θ 1 0 ω z +
      (β*Island.gain k θ z.1 z.2) • (z.1.val,-z.2.val) := by
    rw [swirl_form,swirl_form]
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_mk,smul_eq_mul] <;> ring
  have hy : |z.2.val| ≤ B.Q := (abs_le.mpr z.2.property).trans_eq hb.2.1
  rw [moving,moving,Drive.drift_operator _ hd,Drive.drift_operator _ hd,he,map_add,
    map_smul,smul_eq_mul,orbit_slope hh,displaced hu hy]
  unfold point
  ring

end Fusion.Geometry.Flight
