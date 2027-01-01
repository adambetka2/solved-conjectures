module

public import Fusion.Transport.WaveCancel
public import Fusion.Transport.MarkDrift
public import Fusion.Transport.DriftOperator

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry

variable {B : FlightBox} {S : Cell} {F : Flux S} {k θ q r b p t β ω M : ℝ} {w z : ℝ × ℝ}

def sine (p t x : ℝ) := sin (p*(x-t))

def cosine (p t x : ℝ) := cos (p*(x-t))

theorem sine_smooth (p t : ℝ) : ContDiff ℝ 2 (sine p t) :=
  (contDiff_const.mul (contDiff_id.sub contDiff_const)).sin

theorem cosine_smooth (p t : ℝ) : ContDiff ℝ 2 (cosine p t) :=
  (contDiff_const.mul (contDiff_id.sub contDiff_const)).cos

theorem sine_slope (p t : ℝ) : deriv (sine p t) = fun x => cosine p t x*p := by
  funext x
  have he := (((hasDerivAt_id' x).sub_const t).const_mul p).sin.deriv
  unfold sine cosine
  simpa only [mul_one] using he

theorem cosine_slope (p t : ℝ) : deriv (cosine p t) = fun x => -sine p t x*p := by
  funext x
  have he := (((hasDerivAt_id' x).sub_const t).const_mul p).cos.deriv
  unfold sine cosine
  simpa only [mul_one] using he

theorem sine_curve (p t x : ℝ) : deriv (deriv (sine p t)) x = -sine p t x*p*p := by
  have he := (((cosine_smooth p t).differentiable (by decide) x).hasDerivAt.mul_const p).deriv
  rw [sine_slope,he,cosine_slope]

theorem cosine_curve (p t x : ℝ) : deriv (deriv (cosine p t)) x = -(cosine p t x*p)*p := by
  have he := (((sine_smooth p t).differentiable (by decide) x).hasDerivAt.neg.mul_const p).deriv
  simp only [Pi.neg_apply] at he
  rw [cosine_slope,he,sine_slope]

def factor (k θ : ℝ) (v : Flow S) (p e : ℝ) (U V : Test) (z : Rect S) : ℝ :=
  moving k θ v U z - S.a^2*p^2*Geometry.normSq k z.1 z.2*U (point z) +
    e*(p*across v z*V (point z)+S.a^2*p*Island.slopeCost k V z.1 z.2)

theorem marked_pair (k θ : ℝ) (v : Flow S) (p t : ℝ) {U V : Test}
    (hu : ContDiff ℝ 2 U) (hv : ContDiff ℝ 2 V) (z : Rect S) :
    moving k θ v (marked U (sine p t)+marked V (cosine p t)) z =
      factor k θ v p (-1) U V z*sine p t (z.1.val*z.2.val)+
      factor k θ v p 1 V U z*cosine p t (z.1.val*z.2.val) := by
  have hs := sine_smooth p t
  have hc := cosine_smooth p t
  rw [moving_add k θ v (marked_smooth hu hs) (marked_smooth hv hc),
    moving_mark k θ v hu hs,moving_mark k θ v hv hc,sine_curve,cosine_curve,sine_slope,cosine_slope]
  simp only [factor,point]
  ring

theorem response_rate (B : FlightBox) (k θ : ℝ) (v : Flow S) (q r b p t : ℝ) (z : Rect S) :
    let U := realPart B q r b (k,θ)
    let V := imagPart B q r b (k,θ)
    moving k θ v (response B q r b k θ p t) z =
      factor k θ v p (-1) U V z*sine p t (z.1.val*z.2.val)+
      factor k θ v p 1 V U z*cosine p t (z.1.val*z.2.val) := by
  intro U V
  have hh : response B q r b k θ p t = marked U (sine p t)+marked V (cosine p t) := by
    funext y
    simp only [response,U,V,realPart,imagPart,Pi.add_apply,marked,Pi.mul_apply,sine,cosine,sin_add]
    ring
  rw [hh]
  exact marked_pair k θ v p t (real_smooth B q r b _) (imag_smooth B q r b _) z

end Wave

end Fusion.Transport
