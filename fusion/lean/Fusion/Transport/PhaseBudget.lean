module

public import Fusion.Transport.PhaseContinuity

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Dispersion

open Island CellTest Geometry Filter Topology Set

def errors (B : FlightBox) (z : Site) :=
  |attenuationError B z.1 z.2| + |lagError B z.1 z.2| + |travelError B z.1 z.2|

def budget (B : FlightBox) (z : Station) :=
  let w := z.2.1
  let y := z.2.2
  exp (-damping B w y) * (1+|realCost B w z.1.1 z.1.2.1 z.1.2.2 y|+
    |imagCost B w z.1.1 z.1.2.1 z.1.2.2 y|+errors B z.2)

theorem errors_cont (B : FlightBox) : Continuous (errors B) := by
  have ha := speed_cont
  have hb := coupling_cont
  have hc := change_smooth.lower.cont
  have hv := (constant_duration B).run
  have hh := (constant_duration B).acceleration
  have hi := (constant_duration B).channel
  have hd := (damping_smooth B).run
  have hg := (damping_smooth B).gradient
  have hj := (delay_smooth B).run
  unfold errors attenuationError lagError travelError Geometry.normSq
  dsimp only
  fun_prop

theorem budget_cont (B : FlightBox) : Continuous (budget B) := by
  have hp : Continuous (@Prod.snd (ℝ × ℝ × ℝ) Site) := continuous_snd
  have ha := (damping_smooth B).slow
  have hb := (damping_smooth B).joint (damping_smooth B)
  have hc := (damping_smooth B).joint (delay_smooth B)
  have hd := (delay_smooth B).slow
  have he := (errors_cont B).comp hp
  have hf := coupling_cont.comp hp
  have hg := (constant_duration B).run.comp hp
  have hh := (delay_smooth B).run.comp hp
  have hi := ((constant_duration B).cross (constant_duration B)).comp hp
  have hj := ((constant_duration B).cross (delay_smooth B)).comp hp
  have hk := ((delay_smooth B).cross (delay_smooth B)).comp hp
  have hl := ((damping_smooth B).cross (constant_duration B)).comp hp
  have hm := (constant_duration B).perp.comp hp
  have hn := (constant_duration B).gradient.comp hp
  have ho := (delay_smooth B).gradient.comp hp
  have hq := (damping_smooth B).cont.comp hp
  simp only [Function.comp_def] at he hf hg hh hi hj hk hl hm hn ho hq
  unfold budget realCost imagCost
  dsimp only
  fun_prop

def band (B : FlightBox) (M : ℝ) : Set Mode :=
  (Icc 0 (1/(2*(B.R+B.Q))) ×ˢ Icc 0 B.Θ) ×ˢ
  (Icc (-√M) (√M) ×ˢ Icc (-√M) (√M)) ×ˢ
  (Icc (-(B.K*√M)) (B.K*√M) ×ˢ Icc (-(B.Ω*√M)) (B.Ω*√M))

def sites (B : FlightBox) (M : ℝ) : Set Site :=
  band B M ×ˢ Icc (-B.R) B.R ×ˢ Icc (-B.Q) B.Q

def range (B : FlightBox) (M : ℝ) : Set Station :=
  (Icc 0 B.K ×ˢ Icc (-B.Ω) B.Ω ×ˢ Icc 0 1) ×ˢ sites B M

theorem band_compact (B : FlightBox) (M : ℝ) : IsCompact (band B M) :=
  (isCompact_Icc.prod isCompact_Icc).prod
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))

theorem sites_compact (B : FlightBox) (M : ℝ) : IsCompact (sites B M) :=
  (band_compact B M).prod (isCompact_Icc.prod isCompact_Icc)

theorem budget_bound (B : FlightBox) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ range B M, budget B z ≤ C := by
  have hc : IsCompact (range B M) :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod (sites_compact B M)
  obtain ⟨C,h⟩ := hc.bddAbove_image (budget_cont B).continuousOn
  exact ⟨max 1 C,lt_max_of_lt_left one_pos,fun _ hz =>
    (h (mem_image_of_mem _ hz)).trans (le_max_right _ _)⟩

end Dispersion

end Fusion.Transport
