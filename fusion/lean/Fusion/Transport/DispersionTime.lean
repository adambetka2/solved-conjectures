module

public import Fusion.Transport.DispersionWindow

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Dispersion

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {w : Mode} {x y k θ a e β ω p t : ℝ} {z : ℝ × ℝ} {S : Cell} {F : Flux S} {u : Test}

theorem instant_rates (hz : B.l^2/2 < z.1*z.2) :
    Wave.run (duration B) z = -(z.1^2+z.2^2) ∧
    Wave.channel (duration B) z = -(z.1*z.2)*(z.1^2+z.2^2)/B.R^2 := by
  have hx := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).pow 2).const_sub (B.R^2)
  have hy := HasFDerivAt.const_add (1:ℝ)
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).pow 2).mul_const (B.R^2)⁻¹)
  have hd := ((hx.fun_mul hy).mul_const (2:ℝ)⁻¹).fderiv
  have hr := B.span
  have he := (restrict_near (Flight.potential B.R) hz).fderiv_eq (𝕜 := ℝ)
  rw [Wave.run,Wave.channel,duration,he]
  unfold Flight.potential
  simp only [div_eq_mul_inv,hd]
  constructor <;> simp <;> field_simp <;> ring

def acceleration (u : Test) (z : ℝ × ℝ) := deriv (deriv (orbit z.1 z.2 u)) 0

theorem orbit_run (hu : ContDiff ℝ 2 u) (x y t : ℝ) :
    deriv (orbit x y u) t = Wave.run u (x*exp t,y*exp (-t)) :=
  ((hu.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t
    ((flow_left x t).prodMk (flow_right y t))).deriv

theorem duration_rate (hz : B.l^2/2 < x*y) :
    acceleration (duration B) (x,y) = -2*(x^2-y^2) := by
  have he : deriv (orbit x y (duration B)) =
      (fun t => -((x*exp t)^2+(y*exp (-t))^2)) := by
    funext t
    rw [orbit_run (duration_smooth B)]
    exact (instant_rates (z := (x*exp t,y*exp (-t))) (by simpa only [flow_label])).1
  have hd := (((flow_left x 0).pow 2).add ((flow_right y 0).pow 2)).neg
  rw [acceleration,he]
  erw [hd.deriv]
  simp
  ring

theorem damping_rate (hy : |y| ≤ B.Q) (hz : B.l^2/2 < x*y) (w : Mode) :
    Wave.run (damping B w) (x,y) = -dampRate w (x,y) :=
  travel_rate (damp_smooth.lower.slice w) hy hz

theorem delay_rate (hy : |y| ≤ B.Q) (hz : B.l^2/2 < x*y) (w : Mode) :
    Wave.run (delay B w) (x,y) = -tiltRate B w (x,y) :=
  travel_rate ((tilt_smooth B).slice w) hy hz

theorem damping_gradient (hz : B.l^2/2 < x*y) (w : Mode) :
    Wave.gradient w.1.1 (damping B w) (x,y) = Wave.gradient w.1.1 (action B w) (x,y) :=
  Wave.gradient_same (restrict_near _ hz) _

end Dispersion

end Fusion.Transport
