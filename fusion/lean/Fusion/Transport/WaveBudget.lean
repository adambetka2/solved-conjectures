module

public import Fusion.Transport.WaveSmooth

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry

variable {B : FlightBox} {S : Cell} {F : Flux S} {k θ q r b p t β ω M : ℝ} {w z : ℝ × ℝ}

variable {U V : Bundle}

theorem smooth.budget (h : smooth U) (B : FlightBox) :
    Continuous (fun z : Node => Flight.budget B (U z.1) z.2) := by
  have hp : ContDiff ℝ 2 (lift U) := h
  have ht : ContDiff ℝ 2 (Function.uncurry fun z : Node => orbit z.2.2.1 z.2.2.2 (U z.1 z.2.1)) :=
    h.family.comp (contDiff_fst.prodMk ((contDiff_fst.snd.snd.fst.mul contDiff_snd.exp).prodMk
      (contDiff_fst.snd.snd.snd.mul contDiff_snd.neg.exp)))
  obtain ⟨h₁,h₂⟩ := derivatives_at_zero ht
  have hc := perpendicular_continuous (f := fun z : Node => U z.1 z.2.1) (k := fun z => z.2.1.1)
    h.family contDiff_snd.snd.fst contDiff_snd.snd.snd continuous_snd.fst.fst
  exact (((h₂.abs.add (continuous_const.mul h₁.abs)).add (continuous_const.mul hc.abs)).add
    (continuous_const.mul h.channel.abs)).add hp.continuous.abs

theorem smooth.slope (h : smooth U) :
    Continuous (fun z : Node => Island.slopeCost z.2.1.1 (U z.1 z.2.1) z.2.2.1 z.2.2.2) := by
  have hp : ContDiff ℝ 2 (lift U) := h
  exact h.gradient.sub (((continuous_const.mul (continuous_snd.fst.fst.pow 2)).mul
    ((continuous_snd.snd.fst.add continuous_snd.snd.snd).pow 2)).mul hp.continuous)

def correction (B : FlightBox) (U : Bundle) (z : Node) : ℝ :=
  |z.1.1| *(B.Ω*|gradient z.2.1.1 (integral B radial z.2.1) z.2.2|+
    B.K^2*|gradient z.2.1.1 (bends B z.1 z.2.1) z.2.2|)*|lift U z|

def price (B : FlightBox) (U V : Bundle) (z : Node) : ℝ :=
  let u := U z.1 z.2.1
  let v := V z.1 z.2.1
  let s := z.2.2.1^2+z.2.2.2^2
  max (Flight.budget B (U z.1) z.2) (max |run u z.2.2| (max |channel u z.2.2|
    (max (s*|v z.2.2|) (max (correction B U z)
    (|run u z.2.2|+|z.1.1| *s*|u z.2.2|+|z.1.2.1| *s*|v z.2.2|+
      |z.1.2.2| *|Island.slopeCost z.2.1.1 v z.2.2.1 z.2.2.2|)))))

theorem correction_continuous (B : FlightBox) (h : smooth U) :
    Continuous (correction B U) := by
  have hp : ContDiff ℝ 2 (lift U) := h
  have ht := (smooth_base (integral_smooth B radial_smooth)).gradient
  have hz := (bends_smooth B).gradient
  exact (continuous_fst.fst.abs.mul
    ((continuous_const.mul ht.abs).add (continuous_const.mul hz.abs))).mul hp.continuous.abs

theorem price_continuous (B : FlightBox) (hu : smooth U) (hv : smooth V) :
    Continuous (price B U V) := by
  have hf : ContDiff ℝ 2 (lift U) := hu
  have hg : ContDiff ℝ 2 (lift V) := hv
  have hs : Continuous (fun z : Node => z.2.2.1^2+z.2.2.2^2) :=
    (continuous_snd.snd.fst.pow 2).add (continuous_snd.snd.snd.pow 2)
  have he := ((hu.run.abs.add ((continuous_fst.fst.abs.mul hs).mul hf.continuous.abs)).add
    ((continuous_fst.snd.fst.abs.mul hs).mul hg.continuous.abs)).add
      (continuous_fst.snd.snd.abs.mul hv.slope.abs)
  exact (hu.budget B).max (hu.run.abs.max (hu.channel.abs.max
    ((hs.mul hg.continuous.abs).max ((correction_continuous B hu).max he))))

def band (B : FlightBox) (M : ℝ) : Set Modes :=
  Set.Icc (0:ℝ) M ×ˢ Set.Icc (-M) M ×ˢ Set.Icc (-(1+B.K^2*M)) (1+B.K^2*M)

def allowed (B : FlightBox) (M : ℝ) := band B M ×ˢ domain B.R B.Q B.Θ

theorem compact (B : FlightBox) (M : ℝ) : IsCompact (allowed B M) :=
  (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))

theorem price_cap (B : FlightBox) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ allowed B M,
      price B (first B) (second B) z ≤ C ∧ price B (second B) (first B) z ≤ C := by
  have h₁ := price_continuous B (first_smooth B) (second_smooth B)
  have h₂ := price_continuous B (second_smooth B) (first_smooth B)
  obtain ⟨C,h⟩ := (compact B M).bddAbove_image (h₁.max h₂).continuousOn
  exact ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),
    fun _ hz => max_le_iff.mp ((h (Set.mem_image_of_mem _ hz)).trans (le_max_right _ _))⟩

end Wave

end Fusion.Transport
