module

public import Fusion.Geometry.Flight
public import Fusion.Transport.LengthShift

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Flight

open Set Real Transport Island

open MeasureTheory CellTest Gate Filter Topology

variable {B : FlightBox} {P : PathProfile} {c : Cell} {F : Flux c}
    {k θ β ω x y L : ℝ} {u : Test}

def window (B : FlightBox) (x y : ℝ) : ℝ := step (4*(x*y)/B.l^2-1)

def terminal (B : FlightBox) (x : ℝ) : ℝ := log B.R - logBand B.Q (B.l^2) x

def primitive (B : FlightBox) (u : Test) : Test := fun z =>
  window B z.1 z.2 * ∫ t in (0:ℝ)..terminal B z.1, orbit z.1 z.2 u t

theorem window_open (h : B.l^2/2 ≤ x*y) : window B x y = 1 := by
  apply step_one
  have := B.pad
  rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]
  linarith

theorem window_shut (h : x*y ≤ B.l^2/4) : window B x y = 0 := by
  apply step_zero
  have := B.pad
  rw [sub_nonpos,div_le_iff₀ (by positivity)]
  linarith

theorem window_smooth (B : FlightBox) :
    ContDiff ℝ 2 (fun z : ℝ × ℝ => window B z.1 z.2) :=
  step_smooth.comp (((contDiff_const.mul (contDiff_fst.mul contDiff_snd)).div_const _).sub contDiff_const)

theorem terminal_near (hy : |y| ≤ B.Q) (h : B.l^2/4 ≤ x*y) :
    x ≠ 0 ∧ terminal B =ᶠ[𝓝 x] fun z => log B.R-log z := by
  have ht : B.l^2 ≤ 4*B.Q*|x| := by
    have hu : x*y ≤ |x| * B.Q := (le_abs_self (x*y)).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg x))
    linarith
  have := B.pad
  have hx : x ≠ 0 := by
    rintro rfl
    simp only [abs_zero,mul_zero] at ht
    exact (not_lt.mpr ht) (by positivity)
  exact ⟨hx,EventuallyEq.sub EventuallyEq.rfl (logBand_near B.depth (by positivity) ht)⟩

theorem primitive_path (hy : |y| ≤ B.Q) (h : B.l^2/2 ≤ x*y) (u : Test) :
    primitive B u (x,y) = path B.R u x y := by
  have hu := (terminal_near hy (by linarith [sq_nonneg B.l] : B.l^2/4 ≤ x*y)).2.eq_of_nhds
  simp only [primitive,window_open h,one_mul,hu,path,log_abs,orbit]

theorem primitive_end (hx : |x| = B.R) (hy : |y| ≤ B.Q) (u : Test) :
    primitive B u (x,y) = 0 := by
  rcases le_total (x*y) (B.l^2/4) with h|h
  · simp only [primitive,window_shut h,zero_mul]
  have hu := (terminal_near hy h).2.eq_of_nhds
  have hz : terminal B x = 0 := by rw [hu,← hx,log_abs,sub_self]
  simp [primitive,hz]

theorem primitive_smooth (B : FlightBox) (hp : ContDiff ℝ 2 (Function.uncurry P)) :
    ContDiff ℝ 2 (Function.uncurry (fun p => primitive B (P p))) := by
  let E := (ℝ × ℝ) × (ℝ × ℝ)
  let d (z : E) := terminal B z.2.1
  let f (z : E) (t : ℝ) := orbit z.2.1 z.2.2 (P z.1) t
  have hd : ContDiff ℝ 2 d := contDiff_const.sub
    ((logBand_smooth B.Q (B.l^2)).comp contDiff_snd.fst)
  have ht : ContDiff ℝ 2 (fun p : E × ℝ => p.2*d p.1) := contDiff_snd.mul (hd.comp contDiff_fst)
  have hf : ContDiff ℝ 2 (fun p : E × ℝ => f p.1 (p.2*d p.1)) :=
    hp.comp (contDiff_fst.fst.prodMk ((contDiff_fst.snd.fst.mul ht.exp).prodMk
      (contDiff_fst.snd.snd.mul ht.neg.exp)))
  have he : Function.uncurry (fun p => primitive B (P p)) =
      (fun z : E => window B z.2.1 z.2.2 * (d z * ∫ t in (0:ℝ)..1, f z (t*d z))) := by
    funext z
    apply congrArg (fun r => window B z.2.1 z.2.2 * r)
    simpa only [smul_eq_mul,zero_mul,one_mul] using
      (intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) (f z) (d z)).symm
  rw [he]
  exact ((window_smooth B).comp contDiff_snd).mul (hd.mul (hf.parametric_intervalIntegral (n := 2)))

end Fusion.Geometry.Flight
