module

public import Fusion.Transport.ModeFloor
public import Fusion.Transport.AngularCalibration
public import Fusion.Transport.WaveSmooth

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Angular

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {S : Cell} {F G : Flux S}
    {k θ β ω ω₁ ω₂ p P t z x a b r w M C m₀ κ δ d c ν ζ : ℝ}
    {q v A u y L : ℝ}

abbrev Setting := ℝ × Wave.Modes

def slopeSettings (B : FlightBox) : Set Setting :=
  Icc 0 B.Θ ×ˢ Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ Icc (-B.K) B.K

def sineWeight (B : FlightBox) : Modulation Setting := fun w x =>
  -extent B 1 w.2 x * Wave.second B w.1.2 (w.2.1.1,w.1.1) (location w.2 x)

def cosineWeight (B : FlightBox) : Modulation Setting := fun w x =>
  extent B 1 w.2 x * Wave.first B w.1.2 (w.2.1.1,w.1.1) (location w.2 x)

def slopeCost (B : FlightBox) (m₀ C : ℝ) := 2*unitCost B m₀ 1*C

theorem slopeCost_pos (B : FlightBox) (hm : 0 < m₀) (hc : 0 < C) :
    0 < slopeCost B m₀ C := by
  have he := edge_cost_pos zero_lt_one
  have hu := center_cost_pos B hm zero_lt_one
  have hr := B.span
  unfold slopeCost unitCost
  positivity

def sampleNode (z : (Setting × Pose) × ℝ) : Wave.Node :=
  (z.1.1.2,(z.1.2.1.1,z.1.1.1),location z.1.2 z.2)

theorem node_smooth : ContDiff ℝ 2 sampleNode :=
  contDiff_fst.fst.snd.prodMk ((contDiff_fst.snd.fst.fst.prodMk
    contDiff_fst.fst.fst).prodMk (location_smooth.comp (contDiff_fst.snd.prodMk contDiff_snd)))

theorem weighted_sine (B : FlightBox) :
    ContDiff ℝ 2 (Function.uncurry (sineWeight B)) := by
  have hx : ContDiff ℝ 2 (fun z : (Setting × Pose) × ℝ => (z.1.2,z.2)) :=
    contDiff_fst.snd.prodMk contDiff_snd
  have he := (extent_smooth B 1).comp hx
  have h₂ : ContDiff ℝ 2 (Wave.lift (Wave.second B)) := Wave.second_smooth B
  exact he.neg.mul (h₂.comp node_smooth)

theorem weighted_cosine (B : FlightBox) :
    ContDiff ℝ 2 (Function.uncurry (cosineWeight B)) := by
  have hx : ContDiff ℝ 2 (fun z : (Setting × Pose) × ℝ => (z.1.2,z.2)) :=
    contDiff_fst.snd.prodMk contDiff_snd
  have he := (extent_smooth B 1).comp hx
  have h₁ : ContDiff ℝ 2 (Wave.lift (Wave.first B)) := Wave.first_smooth B
  exact he.mul (h₁.comp node_smooth)

theorem weights (B : FlightBox) :
    ∃ C : ℝ, 0 < C ∧ Calibrated B (slopeSettings B) (sineWeight B) C ∧
      Calibrated B (slopeSettings B) (cosineWeight B) C := by
  have hh : IsCompact (slopeSettings B) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hv : Convex ℝ (slopeSettings B) :=
    (convex_Icc _ _).prod ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)))
  exact calibrate_pair B hh hv (weighted_sine B) (weighted_cosine B)

theorem flat_track (hb : B.contains S k θ) (hm : 0 < m₀) (hl : m₀ ≤ S.m) (hs : S.m ≤ 1)
    (hw : 0 < S.w) : Track B S k 1 0 m₀ 1 := by
  refine ⟨hb.1,hw,hm,zero_lt_one,?_⟩
  intro x hx
  have he : track B S k 1 0 = sampleLabel S k := by ext; simp [track]
  rw [he]
  have hq := sample_rates hb.2.2.2.1.1 (hm.trans_le hl) hs x
  exact ⟨⟨by linarith [hq.1],by linarith [hq.2]⟩,fun h => by linarith [h x hx]⟩

end Angular

end Fusion.Transport
