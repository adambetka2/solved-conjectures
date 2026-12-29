module

public import Fusion.Geometry.SignalFloor

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open Strip

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}
variable {d q l D a α K β₀ w₀ : ℝ}
variable {Y y₀ y₁ τ C : ℝ} {μ : Landing c} {g H H' : ℝ → ℝ}
variable {B : FlightBox} {E M V : ℝ}

structure outcome (O : Optic) (j : ℝ) (c : Cell) (H : ℝ → ℝ) (s L U e : ℝ) : Prop where
  top : ∃ y, O.highest H y
  crest : ∀ y₀, O.highest (O.benchMean j c) y₀ → ∀ y, O.highest H y →
    L*O.peakRate s ≤ O.benchMean j c y₀-H y+e ∧ O.benchMean j c y₀-H y ≤ U*O.peakRate s+e
  observed : ∀ y ∈ O.extent, |O.benchMean j c y-H y| ≤ U*O.spotRate s (O.gap j y)+e
  localBound : ∀ y ∈ O.extent, O.crest j-O.plate j y ∈ Icc 0 (O.w^2/64) →
    L*O.spotRate s (O.gap j y) ≤ O.benchMean j c y-H y+e

variable (p : O.sample B j β V ω c F μ g)

include p

theorem sample.ceiling_rate (hD : 0 < D) (hd : reserves B D) (hy : y ∈ O.extent) :
    O.benchMean j c y-heat μ g y ≤
      (1/B.R^2*(1025*(magnify B)^2))*O.spotRate (O.scattering V) (O.gap j y)+expense B D/β := by
  have ha := p.density (O.plate j y) (mul_pos (zero_lt_one.trans_le (enlarge B)) p.scale)
  have he := O.spot_boost (enlarge B) p.scale (abs_nonneg (O.crest j-O.plate j y))
  have hr := B.span
  refine (p.ceiling hD hd hy).trans (add_le_add ?_ le_rfl)
  rw [p.span,mul_assoc (1/B.R^2),mul_assoc (1025:ℝ)]
  exact mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left he (by norm_num))) (by positivity)

theorem sample.result (hc : gains B C) (hC : 0 < C) (hD : 0 < D) (hd : reserves B D) :
    O.outcome j c (heat μ g) (O.scattering V) (lowerGain B.R C) (upperGain B) (expense B D/β) := by
  have hr := B.span
  have hu := zero_lt_one.trans_le (enlarge B)
  have hh : 0 < 1/B.R^2*(1025*(magnify B)^2) := by positivity
  refine ⟨p.top,?_,?_,fun _ hy hv => p.near_credit hc hC hD hd hy hv⟩
  · intro y₀ hm y hy
    refine ⟨p.core_credit hc hC hD hd hm hy.1,?_⟩
    have ht : heat μ g y₀ ≤ heat μ g y := hy.2 hm.1
    have hs := p.peak_sensitivity hm p.scale
    rw [upperGain]
    linarith only [ht,p.ceiling_rate hD hd hm.1,mul_le_mul_of_nonneg_left hs hh.le]
  intro y hy
  have he := p.floor hc hC hD hd hy
  have hi := mul_nonneg (credit_pos O.H.span).le
    (mul_nonneg (mul_pos hC p.scale).le (O.mass_pos c (O.plate j y) (C*O.scattering V)))
  have ht := mul_nonneg hh.le (O.spot_pos p.scale (O.gap j y)).le
  rw [upperGain,abs_le]
  constructor <;> linarith only [ht,he,hi,p.ceiling_rate hD hd hy]

end Fusion.Geometry.Optic
