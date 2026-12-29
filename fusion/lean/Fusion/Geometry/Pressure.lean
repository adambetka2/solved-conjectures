module

public import Fusion.Geometry.FixedCost
public import Fusion.Geometry.Fringe
public import Fusion.Geometry.Coincidence
public import Fusion.Geometry.Minimax
public import Fusion.Transport.FixedGuide

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Transport Set

variable {D : Hardware} {S : Section} {B : Limits} {p : Shot S} {c : Cell}
    {ρ h k : ℝ} {K : Coefficients c} {F : Flux c}

theorem distance_pos (D : Hardware) (S : Section) : 0 < D.distanceSum S :=
  add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg S.normal S.reach) D.P.thickness) D.P.width

theorem lower_valid (hc : D.matchesCell S p.m p.A p.Z p.u c) :
    D.lowerHeight S ≤ |c.c| - |c.m| * (c.w + c.b) := by
  obtain ⟨_, _, _, _, hb, hw, _, hy, hm⟩ := hc
  rw [hb, hw, hy, hm]
  have hu := mul_le_mul p.state.1 ((abs_sub _ _).trans (add_le_add p.state.2.1 p.current))
    (abs_nonneg _) S.nonneg
  rw [← abs_mul] at hu
  have he := mul_le_mul_of_nonneg_right p.state.1 (add_nonneg D.P.thickness D.P.width.le)
  unfold lowerHeight distanceSum
  linarith [(abs_le.mp hu).1, (abs_le.mp p.state.2.2).2,
    le_abs_self (S.L + p.m * (p.A - p.u) - p.Z)]

theorem missed_mass (hc : D.matchesCell S p.m p.A p.Z p.u c) (hu : D.regularBand S ρ h k) :
    c.labelMass ρ + c.cornerMass ρ ≤ 4 * h := by
  obtain ⟨hρ, hh, hk, hw, hm, hs⟩ := hu
  have hc' := hc
  obtain ⟨_, _, hq, hp, hb, hv, _⟩ := hc'
  have he : labelWidth c h k := by rwa [labelWidth, hp, hb, hv]
  have hf := Source.corner_bound hρ.1 hh hk he (by rwa [hq])
  have hg : c.labelMass ρ ≤ 2 * h := by
    rcases hs with ⟨hT, hs⟩ | hs
    · exact uniform_source hT p.state p.current hc hρ.1 hh hk he (by rw [hv,hb]; exact hs)
    · have h₀ := (Source.label_upper hρ.1 hh.1 hk he).1
        (hs.trans (mul_le_mul_of_nonneg_right (lower_valid hc) hk.le))
      linarith [hh.1]
  linarith

theorem factor_bound (hc : D.matchesCell S p.m p.A p.Z p.u c) :
    c.factor (1 / (layer D.ℓ p.m) ^ 2) ≤ D.guideFactor := by
  obtain ⟨_, hr, hq, _⟩ := hc
  rw [Cell.factor, Cell.diameterSq, hr, hq, guideFactor, one_div, inv_mul_eq_div]
  exact add_le_add_right (div_le_div_of_nonneg_left (by positivity) (pow_pos D.guide 2)
    (pow_le_pow_left₀ D.guide.le (layer_floor D.guide _) _)) _

theorem conductance_nonneg (D : Hardware) : 0 ≤ D.conductanceCost := by
  unfold conductanceCost secondRatio secondWeight firstWeight guideFactor
  positivity

theorem pressure_estimate (hc : D.matchesCell S p.m p.A p.Z p.u c)
    (hf : D.solution p.m K F) (hu : D.regularBand S ρ h k) (σ : ℝ) (hσ : branch σ) :
    |F.observed σ - D.pressure p.m c σ| ≤ D.fixedError S ρ h := by
  have hθ : 0 ≤ 1 / (layer D.ℓ p.m) ^ 2 := by positivity
  have hg := Coefficients.guide_of_normalized (D.layer_pos p.m) hf.1
  have hρ := hu.1.1
  have hr : ρ ≤ c.R * c.Q := by rw [hc.2.1, hc.2.2.1]; exact hu.1.2
  have he := Flux.collector_estimate hθ hg hf.2.2 hρ hr hσ
  refine he.trans (add_le_add (missed_mass hc hu) ?_)
  refine (F.cost_bound K hθ (factor_bound hc) hρ hr).trans ?_
  rw [hf.2.1, zero_mul, zero_div, allowance, hc.2.1, hc.2.2.1]
  simp only [mul_zero, add_zero]
  rw [hc.1]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (D.P.positive p.m).le hρ.le)
      (div_le_div_of_nonneg_right (layer_roof D.P.layer_pos p.state.1) hρ.le) _)
    D.conductance_nonneg

theorem pressure_invariant (a : ℝ) (ha : 0 < a) {c' : Cell}
    (hc : D.matchesCell S p.m p.A p.Z p.u c) (hc' : (D.narrow a ha).matchesCell S p.m p.A p.Z p.u c')
    (σ : ℝ) : (D.narrow a ha).pressure p.m c' σ = D.pressure p.m c σ := by
  obtain ⟨_, hr, hq, hp, hb, hw, hd, hy, hm⟩ := hc
  obtain ⟨_, hr', hq', hp', hb', hw', hd', hy', hm'⟩ := hc'
  unfold pressure Cell.reference Cell.incident Cell.sourceY
  simp only [hr, hq, hp, hb, hw, hd, hy, hm, hr', hq', hp', hb', hw', hd', hy', hm', narrow]

theorem reference_invariant (B : Limits) (hb : D.box S) (a : ℝ) (ha : 0 < a) (X : Options S) :
    (D.narrow a ha).referenceBounds B X = D.referenceBounds B X := by
  have hx : (D.narrow a ha).box S := hb
  have he (p : Shot S) (c c' : Cell) (hc : D.matchesCell S p.m p.A p.Z p.u c)
      (hc' : (D.narrow a ha).matchesCell S p.m p.A p.Z p.u c') :
      (D.narrow a ha).referenceLoss B p.m c' = D.referenceLoss B p.m c := by
    simp only [referenceLoss, pressure_invariant a ha hc hc']
  ext z
  constructor
  · rintro ⟨E, hE, h⟩
    refine ⟨E, hE, fun p hp => ⟨(h p hp).1, ?_⟩⟩
    intro c hc
    obtain ⟨c', hc'⟩ := matching_cell hx p.state p.current
    exact (he p c c' hc hc').ge.trans ((h p hp).2 c' hc')
  · rintro ⟨E, hE, h⟩
    refine ⟨E, hE, fun p hp => ⟨(h p hp).1, ?_⟩⟩
    intro c' hc'
    obtain ⟨c, hc⟩ := matching_cell hb p.state p.current
    exact (he p c c' hc hc').le.trans ((h p hp).2 c hc)

end Fusion.Geometry.Hardware
