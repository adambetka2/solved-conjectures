module

public import Fusion.Transport.WaveScale

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry

variable {B : FlightBox} {S : Cell} {F : Flux S} {k θ q r b p t β ω M : ℝ} {w z : ℝ × ℝ}

abbrev Modes := ℝ × ℝ × ℝ

abbrev Node := Modes × Parameters

abbrev Bundle := Modes → PathProfile

def lift (P : Bundle) (z : Node) := P z.1 z.2.1 z.2.2

def smooth (P : Bundle) := ContDiff ℝ 2 (lift P)

def amps (B : FlightBox) : Bundle := fun j => magnitude B j.1

def bends (B : FlightBox) : Bundle := fun j => integral B (skew B j.1)

def shifts (B : FlightBox) : Bundle := fun j => angleShift B j.1 j.2.1 j.2.2

def first (B : FlightBox) : Bundle := fun j => realPart B j.1 j.2.1 j.2.2

def second (B : FlightBox) : Bundle := fun j => imagPart B j.1 j.2.1 j.2.2

theorem smooth_base {P : PathProfile} (hp : ContDiff ℝ 2 (Function.uncurry P)) :
    smooth (fun _ => P) := hp.comp contDiff_snd

theorem amps_smooth (B : FlightBox) : smooth (amps B) :=
  (contDiff_fst.fst.neg.mul ((integral_smooth B spread_regular).comp contDiff_snd)).exp

theorem bends_smooth (B : FlightBox) : smooth (bends B) := by
  have he : lift (bends B) = fun z : Node =>
      integral B drift z.2.1 z.2.2-z.1.1*integral B (slope B) z.2.1 z.2.2 := by
    funext z
    exact congrFun (skew_integral B z.1.1 z.2.1) z.2.2
  rw [smooth,he]
  exact ((integral_smooth B drift_smooth).comp contDiff_snd).sub
    (contDiff_fst.fst.mul ((integral_smooth B (slope_smooth B)).comp contDiff_snd))

theorem shifts_smooth (B : FlightBox) : smooth (shifts B) := by
  have hb : ContDiff ℝ 2 (lift (bends B)) := bends_smooth B
  exact (contDiff_fst.snd.fst.mul ((integral_smooth B radial_smooth).comp contDiff_snd)).add
    (contDiff_fst.snd.snd.mul hb)

theorem first_smooth (B : FlightBox) : smooth (first B) := by
  have ha : ContDiff ℝ 2 (lift (amps B)) := amps_smooth B
  have ht : ContDiff ℝ 2 (lift (shifts B)) := shifts_smooth B
  exact ha.mul ht.cos

theorem second_smooth (B : FlightBox) : smooth (second B) := by
  have ha : ContDiff ℝ 2 (lift (amps B)) := amps_smooth B
  have ht : ContDiff ℝ 2 (lift (shifts B)) := shifts_smooth B
  exact ha.mul ht.sin

variable {P : Bundle}

theorem smooth.test (h : smooth P) (j : Modes) (w : ℝ × ℝ) : ContDiff ℝ 2 (P j w) := by
  have hp : ContDiff ℝ 2 (lift P) := h
  exact hp.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

theorem smooth.family (h : smooth P) :
    ContDiff ℝ 2 (Function.uncurry fun z : Node => P z.1 z.2.1) := by
  have hp : ContDiff ℝ 2 (lift P) := h
  exact hp.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk contDiff_snd))

theorem smooth.push (h : smooth P) {f : Node → ℝ × ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (fun z : Node => fderiv ℝ (P z.1 z.2.1) z.2.2 (f z)) :=
  (h.family.fderiv_apply contDiff_snd.snd hf le_rfl).continuous

theorem smooth.run (h : smooth P) :
    Continuous (fun z : Node => Wave.run (P z.1 z.2.1) z.2.2) :=
  h.push (contDiff_snd.snd.fst.prodMk contDiff_snd.snd.snd.neg)

theorem smooth.channel (h : smooth P) :
    Continuous (fun z : Node => Wave.channel (P z.1 z.2.1) z.2.2) :=
  h.push (contDiff_snd.snd.snd.prodMk contDiff_snd.snd.fst)

theorem smooth.gradient (h : smooth P) :
    Continuous (fun z : Node => Wave.gradient z.2.1.1 (P z.1 z.2.1) z.2.2) := by
  have hp : ContDiff ℝ 1 (fun z : Node => swing z.2.1.1 z.2.2) := by
    unfold swing heightSq
    fun_prop
  refine (h.push hp).congr ?_
  intro z
  exact (swing_rate (h.test z.1 z.2.1) _ _).symm

end Wave

end Fusion.Transport
