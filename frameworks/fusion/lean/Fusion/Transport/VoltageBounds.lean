module

public import Fusion.Transport.DriftSignal

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island

variable {S : Cell} {F G : Flux S} {k θ ω η d ξ : ℝ} {v w : Flow S}

theorem Island.spread_positive (S : Cell) (k : ℝ) (hn : 0 ≤ η) : 0 < spreadCost S k η := by
  have hp := S.span
  have hq := S.depth
  have hl := S.layer
  unfold spreadCost
  positivity

theorem Flux.spread_signal (ha : Island.admissible S k θ)
    (hF : F.movingSteady k θ v) (hG : G.movingSteady k θ w)
    (ho : 0 ≤ ω) (hv : Island.transverse (v-crossed S k θ ω) η)
    (hw : Island.transverse (w-crossed S k θ (-ω)) η)
    (hg : 4*(k^2*S.a^2) ≤ ω*S.minimumGain k θ-η) :
    (ω*S.minimumGain k θ-η-4*(k^2*S.a^2))*|F.spread k|+
      (ω*S.minimumGain k θ-η)*|G.spread k| ≤ 4*spreadCost S k (ω+η)*F.contrast G := by
  have hp := transverse_sum ha hv
  have hm := transverse_sum ha hw
  rw [abs_of_nonneg ho] at hp
  rw [abs_neg,abs_of_nonneg ho] at hm
  have he := F.projected_pair ha hF hG ho hv hw
  have hl := (F.projected_spread ha hF hp).2.1
  have hr := (G.projected_spread ha hG hm).2.1
  have hg' := (le_trans (by positivity) hg)
  have hc := spread_positive S k hp.1
  linarith only [mul_le_mul_of_nonneg_left he hc.le,
    mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hg),mul_le_mul_of_nonneg_left hr hg']

theorem voltage_bounds : VoltageTarget := by
  intro S k θ v w F G d ξ ha hF hG hd α A J l z W
  constructor
  · intro ζ hv hw
    exact ⟨F.projected_spread ha hF hv,G.projected_spread ha hG hw,
      F.spread_cap ha hF hG hv hw,fun _ => F.transverse_reading ha hF hG hd hv hw⟩
  intro ω η ho hv hw g
  have hd' : F.contrast G ≤ z := le_max_of_le_right (by
    linarith only [(abs_le.mp hd.2).1])
  have hg' : g < 4*α → ω ≤ (η+4*α)/l := by
    intro hg
    rw [le_div_iff₀ (Cell.gain_positive ha)]
    unfold g l at *
    linarith only [hg]
  refine ⟨F.spread_signal ha hF hG ho hv hw,?_,?_⟩
  · intro h
    rcases lt_or_ge g (4*α) with hg|hg
    · exact le_max_of_le_left (hg' hg)
    apply le_max_of_le_right
    rw [le_div_iff₀ (sub_pos.mpr h)]
    have he := F.spread_signal ha hF hG ho hv hw hg
    have hc := spread_positive S k (add_nonneg ho hv.1)
    have hu := mul_le_mul_of_nonneg_left hd' hc.le
    have hb : spreadCost S k (ω+η) = spreadCost S k η + A*ω := by
      unfold A spreadCost
      ring
    rw [hb] at he hu
    change (g-4*α)*|F.spread k|+g*|G.spread k| ≤ _ at he
    unfold g at he
    unfold W
    linarith only [he,hu,show 0 ≤ α*|G.spread k| by unfold α; positivity]
  · intro ν hp hm
    have he := F.projected_floor ha hF hG ho hv hw hp hm
    refine ⟨he,?_⟩
    intro hj
    rcases lt_or_ge g (4*α) with hg|hg
    · exact le_max_of_le_left (hg' hg)
    apply le_max_of_le_right
    rw [le_div_iff₀ (mul_pos (Cell.gain_positive ha) hj)]
    have hc := mul_le_mul_of_nonneg_left hd' (capacity_positive S hp.1).le
    have hl : (ω*l-η-2*α)*J ≤ capacity S ν*F.contrast G := he hg
    linarith only [hl,hc]

end Fusion.Transport
