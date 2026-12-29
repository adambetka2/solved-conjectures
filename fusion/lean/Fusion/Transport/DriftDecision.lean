module

public import Fusion.Transport.DriftRange

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island

theorem drift_decision : DriftDecisionTarget := by
  intro S k θ v w F G d ha hr hF hG hd
  have hp := S.span
  have hα := Cell.reversal_alpha ha hr
  constructor
  · intro hv hw
    have hu := F.reading_lower ha hF hG hd hv hw
    have ht := mul_le_mul_of_nonneg_right (Cell.reversal_rate ha hr)
      (le_max_left 0 (|d|-3*S.R^2/2000))
    have hh := mul_le_mul (show 1/4000+2*(k^2*S.a^2) ≤ 1/4000+2*(1/1000000) by
      linarith only [hα]) (Cell.reversal_boost ha hr) (Cell.boost_zero ha).1 (by norm_num)
    linarith only [ht,hu,hh,le_max_right 0 (|d|-3*S.R^2/2000),le_abs_self d,sq_pos_of_pos hp]
  · intro ω η ho ht hv hw
    have hw' : 0 < ω := lt_of_lt_of_le (by norm_num) ho
    have he := mul_le_mul_of_nonneg_left (Cell.reversal_gain ha hr) hw'.le
    have hg : 4*(k^2*S.a^2) ≤ ω*S.minimumGain k θ-η := by
      linarith only [ho,he,ht,hα]
    have hm := F.crossed_signal ha hF hG hw'.le hv hw hg
    have h₁ : 719/1000*ω ≤ ω*S.minimumGain k θ-η-2*(k^2*S.a^2) := by
      linarith only [ho,he,ht,hα]
    have hl := mul_le_mul h₁ (Cell.reversal_mean hr) (by positivity)
      (le_trans (by positivity) h₁)
    have hc := Cell.reversal_capacity hr ho ht
    have hd' := (abs_le.mp hd.2).1
    by_contra! h
    have hq : F.contrast G ≤ 13*S.R^2/4000 := by linarith only [hd',h]
    have hu := mul_le_mul hq hc (capacity_positive S (add_nonneg hw'.le hv.1)).le (by positivity)
    linarith only [hl,hm,hu,show 0 < ω*S.R^8 by positivity]

end Fusion.Transport
