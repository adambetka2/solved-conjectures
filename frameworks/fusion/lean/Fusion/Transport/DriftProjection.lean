module

public import Fusion.Transport.DriftSpread

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island

variable {S : Cell} {F G : Flux S} {k θ ζ ν d ξ : ℝ} {v w : Flow S}

theorem Flux.transverse_cap (hF : F.movingSteady k θ v) (hG : G.movingSteady k θ w)
    (hv : Island.transverse v ζ) (hw : Island.transverse w ζ) {L : ℝ}
    (hp : F.weighted ≤ L) (hm : G.weighted ≤ L) :
    |F.contrast G| ≤ (ζ+2*(k^2*S.a^2))*L := by
  have hn := hv.1
  obtain ⟨hl,hu⟩ := F.moment_bracket hF (current_interval k hv)
  obtain ⟨hl',hu'⟩ := G.moment_bracket hG (current_interval k hw)
  have ht : 0 ≤ ζ+4*(k^2*S.a^2) := by positivity
  rw [abs_le,contrast]
  constructor
  · linarith only [hl,hu',mul_le_mul_of_nonneg_left hp ht,mul_le_mul_of_nonneg_left hm hn]
  · linarith only [hl',hu,mul_le_mul_of_nonneg_left hm ht,mul_le_mul_of_nonneg_left hp hn]

theorem Flux.spread_cap (ha : Island.admissible S k θ)
    (hF : F.movingSteady k θ v) (hG : G.movingSteady k θ w)
    (hv : Island.transverse v ζ) (hw : Island.transverse w ζ) (hc : 0 < spreadRate S k ζ) :
    2*spreadRate S k ζ*|F.contrast G| ≤ (ζ+2*(k^2*S.a^2))*max (F.spread k) (G.spread k) ∧
    (ζ+2*(k^2*S.a^2))*max (F.spread k) (G.spread k) ≤
      (ζ+2*(k^2*S.a^2))*((S.R*S.Q)^2-S.labelSquare k) := by
  have hn := hv.1
  obtain ⟨hl,_,hu⟩ := F.projected_spread ha hF hv
  obtain ⟨hl',_,hu'⟩ := G.projected_spread ha hG hw
  refine ⟨?_,mul_le_mul_of_nonneg_left (max_le hu hu') (by positivity)⟩
  have ht : 0 < 2*spreadRate S k ζ := by positivity
  rw [mul_comm _ |F.contrast G|,← le_div_iff₀ ht,mul_div_assoc]
  apply F.transverse_cap hF hG hv hw
  · rw [le_div_iff₀ ht,mul_comm]
    exact le_max_of_le_left hl
  · rw [le_div_iff₀ ht,mul_comm]
    exact le_max_of_le_right hl'

theorem Flux.transverse_reading (ha : Island.admissible S k θ)
    (hF : F.movingSteady k θ v) (hG : G.movingSteady k θ w) (hd : F.reading G d ξ)
    (hv : Island.transverse v ζ) (hw : Island.transverse w ζ)
    (hp : limited v ν) (hm : limited w ν) :
    (3/S.factor θ^2-3*ν)*max 0 (|d|-ξ) ≤ (ζ+2*(k^2*S.a^2))*S.boost k 0 := by
  have hn := hv.1
  rw [show 3/S.factor θ^2-3*ν = rate S θ ν 0 by simp [rate]]
  rcases le_or_gt (rate S θ ν 0) 0 with hc|hc
  · exact (mul_nonpos_of_nonpos_of_nonneg hc (le_max_left _ _)).trans
      (mul_nonneg (by positivity) (Cell.boost_zero ha).1)
  have he : max 0 (|d|-ξ) ≤ |F.contrast G| := by
    refine max_le (abs_nonneg _) ?_
    linarith only [(abs_sub_abs_le_abs_sub d (F.contrast G)).trans hd.2]
  rw [mul_comm,← le_div_iff₀ hc,mul_div_assoc]
  exact he.trans (F.transverse_cap hF hG hv hw (F.moving_weight ha hp hF le_rfl hc)
    (G.moving_weight ha hm hG le_rfl hc))

end Fusion.Transport
