import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Sphere
open MeasureTheory Real

noncomputable section
set_option autoImplicit false
namespace QRF.Sphere

def weight (a t : ℝ) := sin t ^ 2 * exp (a*cos t)
def prim (a l b : ℝ) (z : ℝ → ℝ) (t : ℝ) :=
  sin t^3 * exp (a*cos t) * (l*cos t+b*sin t^2) * (z t)^2

variable {z p : ℝ → ℝ}

set_option maxHeartbeats 600000 in
theorem derivative_flux (a l b : ℝ) (t : ℝ)
    (hz : HasDerivAt z (-sin t*p t) t) :
    HasDerivAt (prim a l b z)
      (weight a t * flux a l b (cos t) (sin t^2) (z t) (p t)) t := by
  have hs := hasDerivAt_sin t
  have hc := hasDerivAt_cos t
  have hh := ((((hs.pow 3).mul (hc.const_mul a).exp).mul
     ((hc.const_mul l).add ((hs.pow 2).const_mul b))).mul (hz.pow 2))
  convert hh using 1
  · ext t; rfl
  unfold weight flux
  simp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply, Nat.cast_ofNat]
  norm_num
  ring

theorem integral_flux (a l b : ℝ)
    (hz : ∀ t, HasDerivAt z (-sin t*p t) t) (hp : Continuous p) :
    (∫ t in (0:ℝ)..π, weight a t*flux a l b (cos t) (sin t^2) (z t) (p t)) = 0 := by
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  have hcont : Continuous fun t => weight a t*flux a l b (cos t) (sin t^2) (z t) (p t) := by
    unfold flux weight
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => derivative_flux a l b x (hz x)) (hcont.intervalIntegrable _ _)]
  simp [prim]

theorem integrate_aux (f g h : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (zero : (∫ t in (0:ℝ)..π, h t) = 0)
    (point : ∀ t, h t ≤ f t - 3*g t) :
    3*(∫ t in (0:ℝ)..π, g t) ≤ ∫ t in (0:ℝ)..π, f t := by
  have hc : Continuous (fun t => (3:ℝ)*g t) := continuous_const.mul hg
  have hc' : Continuous (fun t => f t-3*g t) := hf.sub hc
  have hi : (∫ t in (0:ℝ)..π, h t) ≤ ∫ t in (0:ℝ)..π, f t - 3*g t :=
    intervalIntegral.integral_mono_on Real.pi_pos.le
       (hh.intervalIntegrable _ _) (hc'.intervalIntegrable _ _) (fun t _ => point t)
  rw [zero,intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at hi
  exact sub_nonneg.mp hi

theorem integrate (a l b : ℝ) (hz : ∀ t, HasDerivAt z (-sin t*p t) t)
    (hp : Continuous p) (e : ℝ → ℝ) (he : Continuous e)
    (h : ∀ t, 0 ≤ e t-3*(sin t^2*(z t)^2)-
        flux a l b (cos t) (sin t^2) (z t) (p t)) :
    3*(∫ t in (0:ℝ)..π, weight a t * (sin t^2*(z t)^2)) ≤
      ∫ t in (0:ℝ)..π, weight a t * e t := by
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  refine integrate_aux (fun t => weight a t*e t) (fun t => weight a t*(sin t^2*(z t)^2))
    (fun t => weight a t*flux a l b (cos t) (sin t^2) (z t) (p t)) (by unfold weight; fun_prop)
    (by unfold weight; fun_prop) (by unfold weight flux; fun_prop) (integral_flux a l b hz hp) ?_
  intro t
  linarith only [mul_nonneg (show 0 ≤ weight a t by unfold weight; positivity) (h t)]

theorem radial_gap (a : ℝ) (hz : ∀ t, HasDerivAt z (-sin t*p t) t) (hp : Continuous p) :
    3*(∫ t in (0:ℝ)..π, weight a t*(sin t^2*(z t)^2)) ≤
      ∫ t in (0:ℝ)..π, weight a t*(op a (cos t) (sin t^2) (z t) (p t))^2 := by
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  refine integrate a 3 (-3*a/5) hz hp _ (by unfold op; fun_prop) ?_
  intro t
  rw [radial_identity]
  positivity

theorem angular_gap (a : ℝ) (hz : ∀ t, HasDerivAt z (-sin t*p t) t) (hp : Continuous p) :
    3*(∫ t in (0:ℝ)..π, weight a t*(sin t^2*(z t)^2)) ≤
      ∫ t in (0:ℝ)..π, weight a t*ang (cos t) (sin t^2) (z t) (p t) := by
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  refine integrate a 1 (a/5) hz hp _ (by unfold ang; fun_prop) ?_
  intro t
  rw [angular_identity _ _ _ _ _ (by linarith only [sin_sq_add_cos_sq t])]
  positivity

end QRF.Sphere

#print axioms QRF.Sphere.derivative_flux
#print axioms QRF.Sphere.integral_flux
#print axioms QRF.Sphere.integrate_aux
#print axioms QRF.Sphere.integrate
#print axioms QRF.Sphere.radial_gap
#print axioms QRF.Sphere.angular_gap
