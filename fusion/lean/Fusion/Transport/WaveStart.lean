module

public import Fusion.Transport.WaveGradient

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {k θ x y t : ℝ} {S : Cell}

theorem spread_start (hb : B.contains S k θ) (hx : |x| ≤ B.R) (hy : |y| ≤ B.Q)
    (hz : B.l^2/2 < x*y) :
    integral B spread (k,θ) (x,y) = spreadPath B.R k θ (x,y) :=
  ((damp_active B k θ hy hz).trans (damp_near hb hx hy hz.le)).eq_of_nhds

theorem skew_start (hb : B.contains S k θ) (hx : |x| ≤ B.R) (hy : |y| ≤ B.Q)
    (hz : B.l^2/2 ≤ x*y) (q : ℝ) :
    integral B (skew B q) (k,θ) (x,y) = skewPath B.R k θ q (x,y) := by
  have hn := abs_pos.mp ((entrance_pos B).trans (entrance_lt hy hz))
  have ha := hb.2.2.2.1
  have hk := ha.2.1
  rw [hb.1,hb.2.1] at hk
  rw [integral,Flight.primitive_path hy hz,skewPath,Flight.path,Flight.path,log_abs]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (log_distance hx hn)] at hu
  obtain ⟨hl,hr⟩ := orbit_inside B.span hy hn hu
  have ht : B.l^2/2 ≤ x*exp u*(y*exp (-u)) := by rwa [flow_label]
  have hg := gradient_same (damp_near hb hr hl ht) k
  simp only [skew,drift,slope,hg,weight_actual ha.1.le hk hr hl]
  ring

def angleShift (B : FlightBox) (q r b : ℝ) : PathProfile := fun w z =>
  r*integral B radial w z+b*integral B (skew B q) w z

def magnitude (B : FlightBox) (q : ℝ) : PathProfile := fun w z =>
  exp (-q*integral B spread w z)

def response (B : FlightBox) (q r b k θ p t : ℝ) : Test := fun z =>
  magnitude B q (k,θ) z * sin (p*(z.1*z.2-t)+angleShift B q r b (k,θ) z)

theorem spread_regular : ContDiff ℝ 2 (Function.uncurry spread) :=
  spread_smooth.of_le (by decide)

theorem magnitude_smooth (B : FlightBox) (q : ℝ) :
    ContDiff ℝ 2 (Function.uncurry (magnitude B q)) :=
  (contDiff_const.mul (integral_smooth B spread_regular)).exp

theorem shift_smooth (B : FlightBox) (q r b : ℝ) :
    ContDiff ℝ 2 (Function.uncurry (angleShift B q r b)) :=
  (contDiff_const.mul (integral_smooth B radial_smooth)).add
    (contDiff_const.mul (integral_smooth B (skew_smooth B q)))

theorem response_smooth (B : FlightBox) (q r b k θ p t : ℝ) :
    ContDiff ℝ 2 (response B q r b k θ p t) :=
  (Flight.slice_test (magnitude_smooth B q) (k,θ)).mul
    ((contDiff_const.mul ((contDiff_fst.mul contDiff_snd).sub contDiff_const)).add
      (Flight.slice_test (shift_smooth B q r b) (k,θ))).sin

theorem input_point (hb : B.contains S k θ) (hx : B.l ≤ x) (hx' : x+B.l ≤ B.R)
    (hy : B.l ≤ y) (hy' : y+B.l ≤ B.Q) (q r b p t : ℝ) :
    response B q r b k θ p t (x,y) = phase S.R k θ q r b p t (x,y) := by
  have hl := B.pad
  have hz : B.l^2/2 < x*y := by
    linarith only [mul_le_mul hx hy hl.le (hl.le.trans hx),sq_pos_of_pos hl]
  have h₁ : |x| ≤ B.R := by rw [abs_of_pos (hl.trans_le hx)]; linarith
  have h₂ : |y| ≤ B.Q := by rw [abs_of_pos (hl.trans_le hy)]; linarith
  have he : integral B radial (k,θ) (x,y) = timePath B.R (x,y) :=
    Flight.primitive_path h₂ hz.le _
  rw [response,phase,hb.1,magnitude,angleShift,he,spread_start hb h₁ h₂ hz,skew_start hb h₁ h₂ hz.le,
    add_assoc]

theorem wave_input (hb : B.contains S k θ) (β ω p t : ℝ) :
    bentInput S k (fun x y =>
      response B (S.a^2*p^2/β) (p*ω/β) (S.a^2*p/β) k θ p t (x,y)) =
      prediction S k θ β ω p t :=
  Flight.input_congr hb (fun _ _ hx hx' hy hy' => input_point hb hx hx' hy hy' _ _ _ _ _)

end Wave

end Fusion.Transport
