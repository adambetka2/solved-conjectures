module

public import Fusion.Transport.AngularCalibration
public import Fusion.Transport.OrientedSignal

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Angular

open Island CellTest Geometry Filter Topology Set

open Dispersion

variable {B : FlightBox} {S : Cell} {F G : Flux S} {k θ β e ω p t x y a b r w M C m₀ s₀ : ℝ}

variable {D A E L : ℝ} {f U : ℝ → ℝ}

abbrev Knob := Mode × ℝ × ℝ

def settings (B : FlightBox) (e M : ℝ) : Set Knob :=
  band (axesBox B e) M ×ˢ Icc 0 1 ×ˢ Icc (-1) 1

def knob (k θ a β u p τ : ℝ) : Knob := (mode k θ a β u p,1/√β,τ)

def envelope (B : FlightBox) (e : ℝ) : Modulation Knob := fun u x =>
  exp (-damping (axesBox B e) u.1.1 (pivot e u.2 x))

def angle (B : FlightBox) (e : ℝ) : Modulation Knob := fun u x =>
  u.1.2.1*delay (axesBox B e) u.1.1 (pivot e u.2 x)+u.1.2.2*extent B e u.2 x

def axial (B : FlightBox) (e : ℝ) : Modulation Knob := fun u x =>
  envelope B e u x*cos (angle B e u x)

def side (B : FlightBox) (e : ℝ) : Modulation Knob := fun u x =>
  envelope B e u x*sin (angle B e u x)

theorem settings_compact (B : FlightBox) (e M : ℝ) : IsCompact (settings B e M) :=
  (band_compact _ _).prod (isCompact_Icc.prod isCompact_Icc)

theorem settings_convex (B : FlightBox) (e M : ℝ) : Convex ℝ (settings B e M) := by
  have hc : Convex ℝ (band (axesBox B e) M) :=
    ((convex_Icc _ _).prod (convex_Icc _ _)).prod
      (((convex_Icc _ _).prod (convex_Icc _ _)).prod ((convex_Icc _ _).prod (convex_Icc _ _)))
  exact hc.prod ((convex_Icc _ _).prod (convex_Icc _ _))

theorem envelope_smooth (B : FlightBox) (e : ℝ) :
    ContDiff ℝ 2 (Function.uncurry (envelope B e)) := by
  have hd : ContDiff ℝ 2 (Function.uncurry (damping (axesBox B e))) := damping_smooth _
  have hx : ContDiff ℝ 2 (fun z : (Knob × Pose) × ℝ => pivot e z.1.2 z.2) :=
    (pivot_smooth e).comp (contDiff_fst.snd.prodMk contDiff_snd)
  exact (hd.comp (contDiff_fst.fst.fst.prodMk hx)).neg.exp

theorem angle_smooth (B : FlightBox) (e : ℝ) :
    ContDiff ℝ 2 (Function.uncurry (angle B e)) := by
  have hd : ContDiff ℝ 2 (Function.uncurry (delay (axesBox B e))) := delay_smooth _
  have hx : ContDiff ℝ 2 (fun z : (Knob × Pose) × ℝ => pivot e z.1.2 z.2) :=
    (pivot_smooth e).comp (contDiff_fst.snd.prodMk contDiff_snd)
  have hy := (extent_smooth B e).comp
    (show ContDiff ℝ 2 (fun z : (Knob × Pose) × ℝ => (z.1.2,z.2)) from
      contDiff_fst.snd.prodMk contDiff_snd)
  unfold Function.uncurry angle
  dsimp only [Function.comp_def,Function.uncurry] at hy
  exact (contDiff_fst.fst.snd.fst.mul (hd.comp (contDiff_fst.fst.fst.prodMk hx))).add
    (contDiff_fst.fst.snd.snd.mul hy)

theorem axial_smooth (B : FlightBox) (e : ℝ) : ContDiff ℝ 2 (Function.uncurry (axial B e)) :=
  (envelope_smooth B e).mul (angle_smooth B e).cos

theorem side_smooth (B : FlightBox) (e : ℝ) : ContDiff ℝ 2 (Function.uncurry (side B e)) :=
  (envelope_smooth B e).mul (angle_smooth B e).sin

theorem calibration (B : FlightBox) (e M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ Calibrated B (settings B e M) (axial B e) C ∧
      Calibrated B (settings B e M) (side B e) C :=
  calibrate_pair B (settings_compact _ _ _) (settings_convex _ _ _)
    (axial_smooth B e) (side_smooth B e)

end Angular

end Fusion.Transport
