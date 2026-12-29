module

public import Fusion.Transport.DriftInverse

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry

namespace Cell

variable {S : Cell} {k θ ω η : ℝ}

theorem reversal_factor (hr : S.reversalRange k θ) : S.factor θ ≤ 21/20 := by
  rw [factor,diameterSq,hr.1]
  linarith only [hr.2.2.1]

theorem reversal_gain (ha : Island.admissible S k θ) (hr : S.reversalRange k θ) :
    23/25 ≤ S.minimumGain k θ := by
  have hp := S.span
  have hk := ha.1
  have hc := pow_le_pow_left₀ (by positivity) hr.2.1 2
  have hd := zero_lt_one.trans_le (S.factor_one ha.2.2.1)
  rw [minimumGain,le_div_iff₀ hd]
  refine (mul_le_mul_of_nonneg_left (reversal_factor hr) (by norm_num : (0:ℝ) ≤ 23/25)).trans ?_
  apply le_sqrt_of_sq_le
  rw [curvature,hr.1]
  linarith only [hc]

theorem reversal_alpha (ha : Island.admissible S k θ) (hr : S.reversalRange k θ) :
    k^2*S.a^2 ≤ 1/1000000 := by
  have hk := ha.1
  have hl := S.layer
  have he : k*S.a ≤ 1/1000 := by
    linarith only [mul_le_mul_of_nonneg_left hr.2.2.2.1 hk.le,hr.2.1]
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) he 2).trans_eq (by norm_num)

theorem reversal_boost (ha : Island.admissible S k θ) (hr : S.reversalRange k θ) :
    S.boost k 0 ≤ 51*S.R^2/25 := by
  have hk := ha.1
  have hp := S.span
  have hc := pow_le_pow_left₀ (by positivity) hr.2.1 2
  refine (Cell.boost_zero ha).2.trans ?_
  rw [diameterSq,hr.1]
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg S.R)]

theorem reversal_rate (ha : Island.admissible S k θ) (hr : S.reversalRange k θ) :
    27/10 ≤ 3/S.factor θ^2-3*(1/4000) := by
  have hd := zero_lt_one.trans_le (S.factor_one ha.2.2.1)
  rw [le_sub_iff_add_le,le_div_iff₀ (by positivity : 0 < S.factor θ^2)]
  linarith only [pow_le_pow_left₀ hd.le (reversal_factor hr) 2]

theorem reversal_mean (hr : S.reversalRange k θ) : 4*S.R^8/5 ≤ S.insetMean k := by
  have hp := S.span
  apply S.incident_floor ((inset_smooth S).continuous.comp (S.bent_continuous k))
  intro x hx
  obtain ⟨hl,hu⟩ := hr.2.2.2.2 x hx
  have he {t : ℝ} (ht : |t| ≤ 9*S.R/16) : (899/1000)*S.R^4 ≤ S.R^4-t^4 := by
    have hh := pow_le_pow_left₀ (abs_nonneg t) ht 4
    rw [Even.pow_abs (by decide : Even 4)] at hh
    linarith only [hh,show 0 ≤ S.R^4 by positivity]
  change 4*S.R^8/5 ≤ (S.R^4-(bentX k x (S.sourceY x))^4)*(S.Q^4-(bentY k x (S.sourceY x))^4)
  rw [hr.1]
  have hw : 0 ≤ (899/1000)*S.R^4 := by positivity
  exact (by linarith only [show 0 ≤ S.R^8 by positivity] :
    4*S.R^8/5 ≤ (899/1000)*S.R^4*((899/1000)*S.R^4)).trans
      (mul_le_mul (he hl) (he hu) hw (hw.trans (he hl)))

theorem reversal_capacity (hr : S.reversalRange k θ) (ho : 1/10 ≤ ω) (ht : η ≤ ω/5) :
    capacity S (ω+η) ≤ 175*ω*S.R^6 := by
  have hu := pow_le_pow_left₀ S.layer.le hr.2.2.2.1 2
  have he : 17+4*(ω+η)+15/10000 ≤ 175*ω := by linarith only [ho,ht]
  simp only [capacity,hr.1,max_self]
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ S.R^6),
    mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ S.R^4)]

end Cell

end Fusion.Transport
