module

public import Fusion.Transport.WaveStart

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry

variable {B : FlightBox} {S : Cell} {F : Flux S} {k θ q r b p t β ω M : ℝ} {w z : ℝ × ℝ}

def realPart (B : FlightBox) (q r b : ℝ) : PathProfile := fun w =>
  magnitude B q w * (fun z => cos (angleShift B q r b w z))

def imagPart (B : FlightBox) (q r b : ℝ) : PathProfile := fun w =>
  magnitude B q w * (fun z => sin (angleShift B q r b w z))

def swing (k : ℝ) (z : ℝ × ℝ) :=
  (z.2-z.1) • ((1:ℝ),(-1:ℝ))+(heightSq k z.1 z.2*(z.2+z.1)) • ((1:ℝ),(1:ℝ))

def run (u : Test) (z : ℝ × ℝ) := fderiv ℝ u z (z.1,-z.2)

def channel (u : Test) (z : ℝ × ℝ) := fderiv ℝ u z (z.2,z.1)

theorem swing_rate {u : Test} (hu : ContDiff ℝ 2 u) (k : ℝ) (z : ℝ × ℝ) :
    gradient k u z = fderiv ℝ u z (swing k z) := by
  simp only [gradient,Drive.turn (hu.differentiable (by decide)),swing,map_add,map_smul,smul_eq_mul]

theorem real_smooth (B : FlightBox) (q r b : ℝ) (w : ℝ × ℝ) :
    ContDiff ℝ 2 (realPart B q r b w) :=
  (Flight.slice_test (magnitude_smooth B q) w).mul (Flight.slice_test (shift_smooth B q r b) w).cos

theorem imag_smooth (B : FlightBox) (q r b : ℝ) (w : ℝ × ℝ) :
    ContDiff ℝ 2 (imagPart B q r b w) :=
  (Flight.slice_test (magnitude_smooth B q) w).mul (Flight.slice_test (shift_smooth B q r b) w).sin

theorem phase_rate (B : FlightBox) (q r b : ℝ) (w z h : ℝ × ℝ) :
    fderiv ℝ (angleShift B q r b w) z h =
      r*fderiv ℝ (integral B radial w) z h + b*fderiv ℝ (integral B (skew B q) w) z h := by
  have ht := (Flight.slice_test (integral_smooth B radial_smooth) w).differentiable (by decide) z
  have hs := (Flight.slice_test (integral_smooth B (skew_smooth B q)) w).differentiable (by decide) z
  exact (congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L h)
    ((ht.hasFDerivAt.const_mul r).add (hs.hasFDerivAt.const_mul b)).fderiv)

theorem pair_rate (B : FlightBox) (q r b : ℝ) (w z h : ℝ × ℝ) :
    let U := realPart B q r b w
    let V := imagPart B q r b w
    let D := integral B spread w
    let P := angleShift B q r b w
    fderiv ℝ U z h = -q*fderiv ℝ D z h*U z-fderiv ℝ P z h*V z ∧
    fderiv ℝ V z h = -q*fderiv ℝ D z h*V z+fderiv ℝ P z h*U z := by
  have hd := (Flight.slice_test (integral_smooth B spread_regular) w).differentiable (by decide) z
  have hp := (Flight.slice_test (shift_smooth B q r b) w).differentiable (by decide) z
  have he := (hd.hasFDerivAt.const_mul (-q)).exp
  dsimp only [realPart,imagPart,magnitude]
  erw [(he.mul hp.hasFDerivAt.cos).fderiv,(he.mul hp.hasFDerivAt.sin).fderiv]
  simp [magnitude]
  constructor <;> ring

end Wave

end Fusion.Transport
