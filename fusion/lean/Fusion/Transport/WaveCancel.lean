module

public import Fusion.Transport.WavePair

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry

variable {B : FlightBox} {S : Cell} {F : Flux S} {k θ q r b p t β ω M : ℝ} {w z : ℝ × ℝ}

def rest (k θ q r b e : ℝ) (u v : Test) (z : ℝ × ℝ) : ℝ :=
  Island.gain k θ z.1 z.2*run u z - q*Geometry.normSq k z.1 z.2*u z +
    e*(r*Island.gain k θ z.1 z.2*(z.1^2+z.2^2)*v z+b*Island.slopeCost k v z.1 z.2)

theorem run_path {P : PathProfile} (hp : ContDiff ℝ 2 (Function.uncurry P))
    (hy : |z.2| ≤ B.Q) (hz : B.l^2/2 < z.1*z.2) (w : ℝ × ℝ) :
    run (integral B P w) z = -P w z := by
  rw [run,integral,← show (z.1,z.2) = z from rfl,
    Flight.orbit_slope (Flight.primitive_test B (Flight.slice_test hp w))]
  simp only [Flight.displaced (x := z.1) (Flight.slice_test hp w) hy,
    Flight.window_open hz.le,neg_one_mul]

theorem run_spread (hb : B.contains S k θ) (z : Rect S)
    (hz : B.l^2/2 < z.1.val*z.2.val) :
    Island.gain k θ z.1 z.2*run (integral B spread (k,θ)) (point z) =
      -Geometry.normSq k z.1 z.2 := by
  have hy : |(point z).2| ≤ B.Q := (abs_le.mpr z.2.property).trans_eq hb.2.1
  rw [run_path spread_regular hy hz,mul_neg,spread_actual hb.2.2.2.1]

def offset (B : FlightBox) (q k θ : ℝ) (z : ℝ × ℝ) :=
  -2*k^2*(z.1+z.2)^2-q*gradient k (integral B spread (k,θ)) z

theorem run_shift (hb : B.contains S k θ) (z : Rect S)
    (hz : B.l^2/2 < z.1.val*z.2.val) (q r b : ℝ) :
    Island.gain k θ z.1 z.2*run (angleShift B q r b (k,θ)) (point z) =
      -(r*Island.gain k θ z.1 z.2*(z.1.val^2+z.2.val^2)+b*offset B q k θ (point z)) := by
  have hy : |(point z).2| ≤ B.Q := (abs_le.mpr z.2.property).trans_eq hb.2.1
  have hh : run (angleShift B q r b (k,θ)) (point z) =
      r*run (integral B radial (k,θ)) (point z)+b*run (integral B (skew B q) (k,θ)) (point z) :=
    phase_rate _ _ _ _ _ _ _
  rw [hh,run_path radial_smooth hy hz,run_path (skew_smooth B q) hy hz]
  have hs : Island.gain k θ z.1 z.2*skew B q (k,θ) (point z) = offset B q k θ (point z) :=
    skew_actual hb z hz q
  rw [← hs]
  simp only [radial,point]
  ring

theorem slope_pair (B : FlightBox) (k θ q r b : ℝ) (z : ℝ × ℝ) :
    let U := realPart B q r b (k,θ)
    let V := imagPart B q r b (k,θ)
    let T := angleShift B q r b (k,θ)
    Island.slopeCost k U z.1 z.2 = offset B q k θ z*U z-gradient k T z*V z ∧
    Island.slopeCost k V z.1 z.2 = offset B q k θ z*V z+gradient k T z*U z := by
  have hh (u : Test) (hu : ContDiff ℝ 2 u) : Island.slopeCost k u z.1 z.2 =
      fderiv ℝ u z (swing k z)-2*k^2*(z.1+z.2)^2*u z := by
    rw [← swing_rate hu]
    rfl
  have ht := Flight.slice_test (shift_smooth B q r b) (k,θ)
  have hd := Flight.slice_test (integral_smooth B spread_regular) (k,θ)
  have h := pair_rate B q r b (k,θ) z (swing k z)
  dsimp only [offset]
  rw [hh _ (real_smooth B q r b _),hh _ (imag_smooth B q r b _),swing_rate ht,swing_rate hd,h.1,h.2]
  constructor <;> ring

theorem run_pair (B : FlightBox) (q r b k θ : ℝ) (z : ℝ × ℝ) :
    let U := realPart B q r b (k,θ)
    let V := imagPart B q r b (k,θ)
    let D := integral B spread (k,θ)
    let P := angleShift B q r b (k,θ)
    run U z = -q*run D z*U z-run P z*V z ∧
    run V z = -q*run D z*V z+run P z*U z := pair_rate _ _ _ _ _ _ _

theorem cancel (hb : B.contains S k θ) (z : Rect S)
    (hz : B.l^2/2 < z.1.val*z.2.val) (q r b : ℝ) :
    let U := realPart B q r b (k,θ)
    let V := imagPart B q r b (k,θ)
    let T := angleShift B q r b (k,θ)
    rest k θ q r b (-1) U V (point z) = -b*gradient k T (point z)*U (point z) ∧
    rest k θ q r b 1 V U (point z) = -b*gradient k T (point z)*V (point z) := by
  intro U V T
  have ha := run_pair B q r b k θ (point z)
  have hc := slope_pair B k θ q r b (point z)
  have hd := run_spread hb z hz
  have ht := run_shift hb z hz q r b
  simp only [rest,U,V,ha.1,ha.2,hc.1,hc.2]
  dsimp only [point] at hd ht ⊢
  constructor
  · linear_combination -q*U (z.1,z.2)*hd - V (z.1,z.2)*ht
  · linear_combination -q*V (z.1,z.2)*hd + U (z.1,z.2)*ht

theorem gradient_shift (B : FlightBox) (k θ q r b : ℝ) (z : ℝ × ℝ) :
    gradient k (angleShift B q r b (k,θ)) z = r*gradient k (integral B radial (k,θ)) z+
      b*gradient k (integral B (skew B q) (k,θ)) z := by
  rw [swing_rate (Flight.slice_test (shift_smooth B q r b) _),
    swing_rate (Flight.slice_test (integral_smooth B radial_smooth) _),
    swing_rate (Flight.slice_test (integral_smooth B (skew_smooth B q)) _),phase_rate]

end Wave

end Fusion.Transport
