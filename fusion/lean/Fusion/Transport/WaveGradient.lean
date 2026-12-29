module

public import Fusion.Transport.WaveChart
public import Fusion.Geometry.SignalMotion

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {k θ x y t : ℝ} {S : Cell}

def radial : PathProfile := fun _ z => z.1^2+z.2^2

def drift : PathProfile := fun w z =>
  smoothWeight w.1 w.2 z.1 z.2 * (-2*w.1^2*(z.1+z.2)^2)

def slope (B : FlightBox) : PathProfile := fun w z =>
  smoothWeight w.1 w.2 z.1 z.2 * gradient w.1 (damp B w) z

def skew (B : FlightBox) (q : ℝ) : PathProfile := fun w z =>
  drift w z-q*slope B w z

theorem radial_smooth : ContDiff ℝ 2 (Function.uncurry radial) :=
  (contDiff_snd.fst.pow 2).add (contDiff_snd.snd.pow 2)

theorem drift_smooth : ContDiff ℝ 2 (Function.uncurry drift) :=
  (weight_smooth contDiff_fst.fst contDiff_fst.snd contDiff_snd.fst contDiff_snd.snd).mul
    ((contDiff_const.mul (contDiff_fst.fst.pow 2)).mul ((contDiff_snd.fst.add contDiff_snd.snd).pow 2))

theorem damp_slice (B : FlightBox) (w : ℝ × ℝ) : ContDiff ℝ 2 (damp B w) :=
  Flight.slice_test ((damp_smooth B).of_le (by decide)) w

theorem gradient_family {P : PathProfile} (hp : ContDiff ℝ 3 (Function.uncurry P)) :
    ContDiff ℝ 2 (Function.uncurry fun w => gradient w.1 (P w)) := by
  have hd : ContDiff ℝ 3 (Function.uncurry fun z : Parameters => P z.1) :=
    hp.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have he (i : ℝ) : ContDiff ℝ 2 (fun z : Parameters =>
      deriv (diagonal z.2.1 z.2.2 i (P z.1)) 0) := by
    have hh : (fun z : Parameters => deriv (diagonal z.2.1 z.2.2 i (P z.1)) 0) =
        (fun z => fderiv ℝ (P z.1) z.2 (1,i)) := by
      funext z
      exact Drive.turn ((Flight.slice_test (hp.of_le (by decide)) z.1).differentiable (by decide)) _ _ _
    rw [hh]
    exact hd.fderiv_apply contDiff_snd contDiff_const le_rfl
  have hh : ContDiff ℝ 2 (fun z : Parameters => heightSq z.1.1 z.2.1 z.2.2) := by
    unfold heightSq
    fun_prop
  exact ((contDiff_snd.snd.sub contDiff_snd.fst).mul (he (-1))).add
    ((hh.mul (contDiff_snd.snd.add contDiff_snd.fst)).mul (he 1))

theorem slope_smooth (B : FlightBox) : ContDiff ℝ 2 (Function.uncurry (slope B)) :=
  (weight_smooth contDiff_fst.fst contDiff_fst.snd contDiff_snd.fst contDiff_snd.snd).mul
    (gradient_family (damp_smooth B))

theorem skew_smooth (B : FlightBox) (q : ℝ) : ContDiff ℝ 2 (Function.uncurry (skew B q)) :=
  drift_smooth.sub (contDiff_const.mul (slope_smooth B))

def integral (B : FlightBox) (P : PathProfile) : PathProfile :=
  fun w => Flight.primitive B (P w)

theorem integral_smooth (B : FlightBox) {P : PathProfile} (hp : ContDiff ℝ 2 (Function.uncurry P)) :
    ContDiff ℝ 2 (Function.uncurry (integral B P)) :=
  Flight.primitive_smooth B hp

theorem skew_integral (B : FlightBox) (q : ℝ) (w : ℝ × ℝ) :
    integral B (skew B q) w =
      fun z => integral B drift w z - q*integral B (slope B) w z := by
  funext z
  have hd := (orbit_smooth (Flight.slice_test drift_smooth w) z.1 z.2).continuous
  have hs := (orbit_smooth (Flight.slice_test (slope_smooth B) w) z.1 z.2).continuous
  have he : orbit z.1 z.2 (skew B q w) =
      fun t => orbit z.1 z.2 (drift w) t-q*orbit z.1 z.2 (slope B w) t := rfl
  simp only [integral,Flight.primitive,he]
  rw [intervalIntegral.integral_sub (hd.intervalIntegrable _ _)
    ((hs.const_mul q).intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  ring

theorem spread_actual (ha : Island.admissible S k θ) (z : Rect S) :
    Island.gain k θ z.1 z.2*spread (k,θ) (point z) = Geometry.normSq k z.1 z.2 := by
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  have hh := (height_range ha.1.le ha.2.1 hx hy).1
  simp only [spread,point]
  rw [weight_eq (by linarith : 1/4 ≤ heightSq k z.1 z.2),← weight_actual ha.1.le ha.2.1 hx hy,
    mul_left_comm,Flight.inverse_speed ha,mul_one]

theorem skew_actual (hb : B.contains S k θ) (z : Rect S)
    (hz : B.l^2/2 < z.1.val*z.2.val) (q : ℝ) :
    Island.gain k θ z.1 z.2*skew B q (k,θ) (point z) =
      -2*k^2*(z.1.val+z.2.val)^2-q*gradient k (integral B spread (k,θ)) (point z) := by
  have hy := (abs_le.mpr z.2.property).trans_eq hb.2.1
  have ht := gradient_same (damp_active B k θ hy hz) k
  simp only [skew,drift,slope,point,integral,ht]
  rw [mul_sub,← mul_assoc,Flight.inverse_speed hb.2.2.2.1,mul_left_comm _ q,
    ← mul_assoc (Island.gain _ _ _ _),Flight.inverse_speed hb.2.2.2.1]
  ring

end Wave

end Fusion.Transport
