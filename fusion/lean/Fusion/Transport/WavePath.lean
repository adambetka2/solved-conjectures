module

public import Fusion.Transport.Wave
public import Fusion.Geometry.FlightRate
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry Filter Topology

variable {B : FlightBox} {k θ x y a t : ℝ}

def floorAt (a t : ℝ) : ℝ := t+(a-t)*smoothTransition (1-t/a)

theorem floor_smooth (a : ℝ) : ContDiff ℝ 3 (floorAt a) :=
  contDiff_id.add ((contDiff_const.sub contDiff_id).mul
    (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const _))))

theorem floor_eq (ha : 0 < a) (ht : a ≤ t) : floorAt a t = t := by
  simp [floorAt,smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((one_le_div ha).mpr ht))]

theorem floor_pos (ha : 0 < a) (t : ℝ) : 0 < floorAt a t := by
  rcases le_or_gt t 0 with ht|ht
  · have hh : 1 ≤ 1-t/a := by linarith only [div_nonpos_of_nonpos_of_nonneg ht ha.le]
    rw [floorAt,smoothTransition.one_of_one_le hh,mul_one,add_sub_cancel]
    exact ha
  rcases le_total a t with h|h
  · rwa [floor_eq ha h]
  exact add_pos_of_pos_of_nonneg ht (mul_nonneg (sub_nonneg.mpr h) (smoothTransition.nonneg _))

def weight (k θ x y : ℝ) : ℝ :=
  (1+θ*Geometry.normSq k x y)/√(floorAt (1/4) (heightSq k x y))

def spread : PathProfile := fun b z =>
  Geometry.normSq b.1 z.1 z.2 * weight b.1 b.2 z.1 z.2

def entrance (B : FlightBox) : ℝ := B.l^2/(4*B.Q)

def horizon (B : FlightBox) (x : ℝ) : ℝ :=
  log B.R-log (floorAt (entrance B^2) (x^2))/2

def damp (B : FlightBox) : PathProfile := fun b z =>
  ∫ t in (0:ℝ)..horizon B z.1, orbit z.1 z.2 (spread b) t

theorem entrance_pos (B : FlightBox) : 0 < entrance B := by
  have hp := B.pad
  have hq := B.depth
  unfold entrance
  positivity

theorem horizon_eq (hx : entrance B ≤ |x|) : horizon B x = log B.R-log x := by
  have he := pow_le_pow_left₀ (entrance_pos B).le hx 2
  rw [sq_abs] at he
  rw [horizon,floor_eq (sq_pos_of_pos (entrance_pos B)) he,log_pow]
  push_cast
  ring

theorem horizon_smooth (B : FlightBox) : ContDiff ℝ 3 (horizon B) :=
  contDiff_const.sub ((((floor_smooth _).comp (contDiff_id.pow 2)).log
    (fun _ => (floor_pos (sq_pos_of_pos (entrance_pos B)) _).ne')).div_const _)

theorem weight_eq (h : 1/4 ≤ heightSq k x y) (θ : ℝ) :
    weight k θ x y = lineWeight k θ x y := by
  rw [weight,lineWeight,floor_eq (by norm_num) h]

theorem spread_smooth : ContDiff ℝ 3 (Function.uncurry spread) := by
  have hh : ContDiff ℝ 3 (fun b : Parameters => heightSq b.1.1 b.2.1 b.2.2) := by
    unfold heightSq
    fun_prop
  have hs : ContDiff ℝ 3 (fun b : Parameters => Geometry.normSq b.1.1 b.2.1 b.2.2) := by
    unfold Geometry.normSq
    fun_prop
  have hn (z : Parameters) := floor_pos (show (0:ℝ) < 1/4 by norm_num) (heightSq z.1.1 z.2.1 z.2.2)
  exact hs.mul ((contDiff_const.add (contDiff_fst.snd.mul hs)).div
    (((floor_smooth _).comp hh).sqrt (fun z => (hn z).ne')) (fun z => (sqrt_pos_of_pos (hn z)).ne'))

theorem damp_smooth (B : FlightBox) : ContDiff ℝ 3 (Function.uncurry (damp B)) := by
  let d := fun z : Parameters => horizon B z.2.1
  let f := fun (z : Parameters) (t : ℝ) => orbit z.2.1 z.2.2 (spread z.1) t
  have hd : ContDiff ℝ 3 d := (horizon_smooth B).comp contDiff_snd.fst
  have ht : ContDiff ℝ 3 (fun p : Parameters × ℝ => p.2*d p.1) :=
    contDiff_snd.mul (hd.comp contDiff_fst)
  have hf : ContDiff ℝ 3 (fun p : Parameters × ℝ => f p.1 (p.2*d p.1)) :=
    spread_smooth.comp (contDiff_fst.fst.prodMk ((contDiff_fst.snd.fst.mul ht.exp).prodMk
      (contDiff_fst.snd.snd.mul ht.neg.exp)))
  have he : Function.uncurry (damp B) = (fun z : Parameters => d z * ∫ t in (0:ℝ)..1, f z (t*d z)) := by
    funext z
    simpa only [smul_eq_mul,zero_mul,one_mul,Function.uncurry,damp,d,f] using
      (intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) (f z) (d z)).symm
  rw [he]
  exact hd.mul (hf.parametric_intervalIntegral (n := 3))

end Wave

end Fusion.Transport
