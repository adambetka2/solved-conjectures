module

public import Fusion.Transport.Dispersion
public import Fusion.Transport.WavePair

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Dispersion

open Island CellTest Geometry Filter Topology Set

abbrev Site := Mode × (ℝ × ℝ)

abbrev Profile := Mode → Test

def smoothAt (n : ℕ) (u : Profile) : Prop := ContDiff ℝ n (Function.uncurry u)

def smoothR (w : Mode) : Test := fun z =>
  1/Wave.floorAt 1 (1+w.1.2*Geometry.normSq w.1.1 z.1 z.2)

def smoothH (w : Mode) : Test := fun z => heightSq w.1.1 z.1 z.2

def smoothL (w : Mode) : Test := fun z => Wave.weight w.1.1 w.1.2 z.1 z.2

def smoothChange (w : Mode) : Test := fun z =>
  let d := z.1^2-z.2^2
  (-(w.1.1^2))*d*smoothR w z - 2*w.1.2*(smoothR w z)^2*(smoothH w z)^2*d

def dampRate (w : Mode) : Test := fun z => loss w (smoothH w z*smoothR w z) (smoothL w z) z

def travel (B : FlightBox) (u : Test) : Test := fun z =>
  ∫ t in (0:ℝ)..Wave.horizon B z.1, orbit z.1 z.2 u t

def action (B : FlightBox) : Profile := fun w => travel B (dampRate w)

def tiltRate (B : FlightBox) (w : Mode) : Test := fun z =>
  correction B.R w (smoothH w z*smoothR w z) (smoothL w z)
    (smoothChange w z) (dampRate w z) (Wave.gradient w.1.1 (action B w) z) z

def shift (B : FlightBox) : Profile := fun w => travel B (tiltRate B w)

theorem shape_smooth :
    ContDiff ℝ 3 (fun b : Site => Geometry.normSq b.1.1.1 b.2.1 b.2.2) := by
  unfold Geometry.normSq
  fun_prop

theorem height_smooth : smoothAt 3 smoothH := by
  unfold smoothAt Function.uncurry smoothH heightSq
  fun_prop

theorem strength_smooth : smoothAt 3 smoothR :=
  contDiff_const.div ((Wave.floor_smooth _).comp (contDiff_const.add
    (contDiff_fst.fst.snd.mul shape_smooth))) (fun _ => (Wave.floor_pos one_pos _).ne')

theorem line_smooth : smoothAt 3 smoothL := by
  have hn (z : Site) := Wave.floor_pos (show (0:ℝ) < 1/4 by norm_num) (smoothH z.1 z.2)
  exact (contDiff_const.add (contDiff_fst.fst.snd.mul shape_smooth)).div
    (((Wave.floor_smooth _).comp (show ContDiff ℝ 3 (Function.uncurry smoothH) from
      height_smooth)).sqrt (fun z => (hn z).ne')) (fun z => (sqrt_pos_of_pos (hn z)).ne')

theorem change_smooth : smoothAt 3 smoothChange := by
  have hr : ContDiff ℝ 3 (fun z : Site => smoothR z.1 z.2) := strength_smooth
  have hh : ContDiff ℝ 3 (fun z : Site => smoothH z.1 z.2) := height_smooth
  unfold smoothAt Function.uncurry smoothChange
  fun_prop

theorem damp_smooth : smoothAt 3 dampRate := by
  have hr : ContDiff ℝ 3 (fun z : Site => smoothR z.1 z.2) := strength_smooth
  have hh : ContDiff ℝ 3 (fun z : Site => smoothH z.1 z.2) := height_smooth
  have hl : ContDiff ℝ 3 (fun z : Site => smoothL z.1 z.2) := line_smooth
  have hm := shape_smooth
  unfold smoothAt Function.uncurry dampRate loss
  fun_prop

variable {n : ℕ} {u : Profile}

theorem smoothAt.slice (h : smoothAt n u) (w : Mode) : ContDiff ℝ n (u w) :=
  by
  have hd : ContDiff ℝ n (Function.uncurry u) := h
  exact hd.comp ((contDiff_const (c := w)).prodMk contDiff_id)

theorem smoothAt.lower (h : smoothAt 3 u) : smoothAt 2 u :=
  ContDiff.of_le h (by decide)

theorem smoothAt.travel (h : smoothAt n u) (hle : n ≤ 3) (B : FlightBox) :
    smoothAt n (fun w => Dispersion.travel B (u w)) := by
  let d := fun z : Site => Wave.horizon B z.2.1
  let f := fun (z : Site) (t : ℝ) => orbit z.2.1 z.2.2 (u z.1) t
  have hd : ContDiff ℝ n d := ((Wave.horizon_smooth B).of_le (by exact_mod_cast hle)).comp
    contDiff_snd.fst
  have ht : ContDiff ℝ n (fun p : Site × ℝ => p.2*d p.1) := contDiff_snd.mul (hd.comp contDiff_fst)
  have hf : ContDiff ℝ n (fun p : Site × ℝ => f p.1 (p.2*d p.1)) :=
    ContDiff.comp h (contDiff_fst.fst.prodMk ((contDiff_fst.snd.fst.mul ht.exp).prodMk
      (contDiff_fst.snd.snd.mul ht.neg.exp)))
  have he : Function.uncurry (fun w => Dispersion.travel B (u w)) =
      (fun z : Site => d z * ∫ t in (0:ℝ)..1, f z (t*d z)) := by
    funext z
    simpa only [smul_eq_mul,zero_mul,one_mul,Function.uncurry,Dispersion.travel,d,f] using
      (intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) (f z) (d z)).symm
  rw [smoothAt,he]
  exact hd.mul (hf.parametric_intervalIntegral (n := n))

theorem action_smooth (B : FlightBox) : smoothAt 3 (action B) :=
  damp_smooth.travel le_rfl B

theorem smoothAt.transverse (h : smoothAt 3 u) :
    smoothAt 2 (fun w => Wave.gradient w.1.1 (u w)) := by
  have hd : ContDiff ℝ 3 (Function.uncurry fun z : Site => u z.1) :=
    ContDiff.comp h (contDiff_fst.fst.prodMk contDiff_snd)
  have hs : ContDiff ℝ 2 (fun z : Site => Wave.swing z.1.1.1 z.2) := by
    unfold Wave.swing heightSq
    fun_prop
  have he : (Function.uncurry fun w => Wave.gradient w.1.1 (u w)) =
      (fun z : Site => fderiv ℝ (u z.1) z.2 (Wave.swing z.1.1.1 z.2)) := by
    funext z
    exact Wave.swing_rate (h.lower.slice _) _ _
  rw [smoothAt,he]
  exact hd.fderiv_apply contDiff_snd hs le_rfl

theorem tilt_smooth (B : FlightBox) : smoothAt 2 (tiltRate B) := by
  have hr : ContDiff ℝ 2 (fun z : Site => smoothR z.1 z.2) := strength_smooth.lower
  have hh : ContDiff ℝ 2 (fun z : Site => smoothH z.1 z.2) := height_smooth.lower
  have hl : ContDiff ℝ 2 (fun z : Site => smoothL z.1 z.2) := line_smooth.lower
  have hj : ContDiff ℝ 2 (fun z : Site => smoothChange z.1 z.2) := change_smooth.lower
  have ha : ContDiff ℝ 2 (fun z : Site => dampRate z.1 z.2) := damp_smooth.lower
  have hg : ContDiff ℝ 2 (fun z : Site => Wave.gradient z.1.1.1 (action B z.1) z.2) :=
    (action_smooth B).transverse
  unfold smoothAt Function.uncurry tiltRate correction
  simp only [Nat.cast_ofNat]
  fun_prop

theorem shift_smooth (B : FlightBox) : smoothAt 2 (shift B) :=
  (tilt_smooth B).travel (by decide) B

end Dispersion

end Fusion.Transport
