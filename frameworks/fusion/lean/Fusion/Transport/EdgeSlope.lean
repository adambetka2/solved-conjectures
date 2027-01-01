module

public import Fusion.Transport.SourceCurve

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

variable {S : Cell} {k x y c : ℝ}

theorem slope_drop (hk : 0 < k) (hm : 0 < S.m) (hu : S.m ≤ 1) (hxy : x ≤ y) :
    2*S.m*(y-x) ≤ deriv (sampleLabel S k) x-deriv (sampleLabel S k) y ∧
    deriv (sampleLabel S k) x-deriv (sampleLabel S k) y ≤ 2*(y-x) := by
  rcases hxy.eq_or_lt with he | he
  · simp [he]
  have h₁ := label_quadratic hk hm hu x y
  have h₂ := label_quadratic hk hm hu y x
  have hp := sub_pos.mpr he
  constructor
  · apply (mul_le_mul_iff_left₀ hp).mp
    linarith only [h₁.2,h₂.2]
  · apply (mul_le_mul_iff_left₀ hp).mp
    linarith only [h₁.1,h₂.1]

theorem left_edge (hk : 0 < k) (hm : 0 < S.m) (hu : S.m ≤ 1) (hxy : x ≤ y)
    (hc : c ≤ x) (h : deriv (sampleLabel S k) c ≤ 0) :
    S.m*(y-c)*(y-x) ≤ sampleLabel S k x-sampleLabel S k y := by
  have he : deriv (sampleLabel S k) x ≤ -(S.m*(x-c)) := by
    linarith only [h,(slope_drop hk hm hu hc).1,mul_nonneg hm.le (sub_nonneg.mpr hc)]
  linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hxy),
    (label_quadratic hk hm hu x y).2]

theorem right_edge (hk : 0 < k) (hm : 0 < S.m) (hu : S.m ≤ 1) (hxy : x ≤ y)
    (hc : y ≤ c) (h : 0 ≤ deriv (sampleLabel S k) c) :
    S.m*(c-x)*(y-x) ≤ sampleLabel S k y-sampleLabel S k x := by
  have he : S.m*(c-y) ≤ deriv (sampleLabel S k) y := by
    linarith only [h,(slope_drop hk hm hu hc).1,mul_nonneg hm.le (sub_nonneg.mpr hc)]
  linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hxy),
    (label_quadratic hk hm hu y x).2]

end Island

end Fusion.Transport
