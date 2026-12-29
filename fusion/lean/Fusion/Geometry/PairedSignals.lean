module

public import Fusion.Geometry.PlateAccuracy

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
variable {L U κ m R : ℝ}

def pairBound (B : FlightBox) (α L U E : ℝ) := 2*U+L+2*distanceCost B α E

theorem tuning.ceiling_pos (p : tuning B α L U E κ m K β₀ w₀) :
    0 < pairBound B α L U E := by
  have := p.lower
  have := p.upper
  have := distance_pos B p.thick p.charge
  unfold pairBound
  positivity

variable (p : tuning B α L U E κ m K β₀ w₀) (e : O.eligible B.R α K β₀ w₀ β γ r)

include p e

variable (a₁ : O.outcome j c H (O.scattering β) L U (E/β))
    (a₂ : O.outcome j c H' (O.scattering γ) L U (E/β))
    (hB : O.box B.Ω B.drive = B)

include a₁ a₂ hB

theorem tuning.maxima (hj : j ∈ Icc O.lo O.hi) (hy : O.highest H y) (hz : O.highest H' z) :
    L/2*O.peakRate (O.scattering β) ≤ H' z-H y ∧
    H' z-H y ≤ pairBound B α L U E*O.peakRate (O.scattering β) := by
  obtain ⟨y₀,hm⟩ := mean_peak hj c
  obtain ⟨hl,hu⟩ := a₁.crest y₀ hm y hy
  obtain ⟨hl',hu'⟩ := a₂.crest y₀ hm z hz
  have h := O.peak_contract (p.base_scale e) (p.fast_scale e) p.small (p.accelerate e)
  have he := p.peak_charge e hB
  have hh := (O.peak_pos (p.base_scale e)).le
  constructor
  · linarith only [hl,hu',he,mul_le_mul_of_nonneg_left h p.upper.le,
      mul_le_mul_of_nonneg_right p.enough hh,mul_nonneg p.lower.le hh]
  rw [pairBound]
  linarith only [hu,hl',he,mul_nonneg p.lower.le (O.peak_pos (p.fast_scale e)).le,
    mul_nonneg p.upper.le hh,mul_nonneg p.lower.le hh,
    mul_nonneg (distance_pos B p.thick p.charge).le hh]

theorem tuning.spot (hj : j ∈ Icc O.lo O.hi) (hy : y ∈ O.extent) :
    |H' y-H y| ≤ pairBound B α L U E*O.spotRate (O.scattering β) (O.gap j y) ∧
    (O.crest j-O.plate j y ∈ Icc 0 (O.w^2/64) →
      L/2*O.spotRate (O.scattering β) (O.gap j y) ≤ H' y-H y) := by
  have hh := (O.spot_pos (p.base_scale e) (O.gap j y)).le
  have hf := O.spot_contract (p.base_scale e) (p.fast_scale e) p.small (p.accelerate e)
    (show 0 ≤ O.gap j y from abs_nonneg _)
  have h₁ := a₁.observed y hy
  have h₂ := a₂.observed y hy
  have ht := mul_le_mul_of_nonneg_right p.enough hh
  have he := mul_le_mul_of_nonneg_left hf p.upper.le
  constructor
  · refine (abs_sub_le _ (O.benchMean j c y) _).trans ?_
    rw [abs_sub_comm (H' y),pairBound]
    linarith only [p.full_charge e hB hj hy,h₁,h₂,ht,he,mul_nonneg p.upper.le hh,
      mul_nonneg p.lower.le hh]
  intro hv
  have h := p.near_charge e hB hv
  change _ ≤ L/8*O.spotRate (O.scattering β) (O.gap j y) at h
  linarith only [a₁.localBound y hy hv,(abs_le.mp h₂).2,h,ht,he]

end Fusion.Geometry.Optic
