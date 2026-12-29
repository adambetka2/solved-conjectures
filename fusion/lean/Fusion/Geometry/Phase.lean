module

public import Fusion.Geometry.Scan
public import Fusion.Geometry.Actuator

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Real Set

variable {k t v : ℝ}

theorem wave_odd (k t : ℝ) : wave k (-t) = -wave k t := by simp [wave,neg_div]

theorem wave_loss (hk : 0 < k) (ht : 0 ≤ t) :
    0 ≤ t - wave k t ∧ t - wave k t ≤ 2 * k ^ 2 * t ^ 3 / 3 := by
  have hp : 0 < 2 * k := by positivity
  have hn := mul_nonneg hp.le ht
  unfold wave
  rw [sub_nonneg, div_le_iff₀ hp, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hp]
  constructor
  · rw [mul_comm t]; exact sin_le hn
  · linarith only [sin_ge_sub_cube hn]

theorem wave_lower (hk : 0 < k) (ht : 0 ≤ t) (h : 2 * k * t ≤ 1 / 2) :
    t / 2 ≤ wave k t := by
  have h₁ := (wave_loss hk ht).2
  have h₂ : (2 * k * t) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by gcongr
  linarith only [ht,h₁,mul_le_mul_of_nonneg_right h₂ ht]

theorem wave_floor (hk : 0 < k) (ht : 0 ≤ t) (h : 2 * k * t ≤ 1 / 2) :
    (k * t) ^ 2 / 2 ≤ 1 - cos (2 * k * t) ∧
    1 - cos (2 * k * t) ≤ 2 * (k * t) ^ 2 := by
  constructor
  · have hp : 0 ≤ k * t := by positivity
    have hu : (k*t) ^ 2 ≤ 1 := by nlinarith
    have hl : k*t / 2 ≤ sin (k*t) := by
      linarith only [hp, sin_ge_sub_cube hp, mul_le_mul_of_nonneg_right hu hp]
    rw [mul_assoc, cos_two_mul']
    nlinarith only [sin_sq_add_cos_sq (k*t), pow_le_pow_left₀ (by positivity) hl 2]
  · linarith only [one_sub_sq_div_two_le_cos (x := 2*k*t)]

theorem phase_bound {m A Z F T : ℝ} (hm : 0 ≤ m) (hm' : m < 1)
    (ha : |A| ≤ F) (hz : |Z| ≤ T) :
    |phase m A Z| ≤ (1 + m) * F + (1 - m) * T := by
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + m),
    abs_of_pos (sub_pos.mpr hm')]
  gcongr

namespace Section

variable {S : Section} {J : Access}

theorem gain_pos (S : Section) : 0 < gain S.M := by
  have := S.nonneg
  unfold gain
  positivity

theorem span_nonneg (S : Section) (J : Access) : 0 ≤ S.span J :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr S.small.le) J.width)
    (mul_nonneg (add_nonneg zero_le_one S.nonneg) J.height)

theorem phase_nonneg (S : Section) : 0 ≤ S.phaseCap :=
  add_nonneg (mul_nonneg (add_nonneg zero_le_one S.nonneg) S.normal)
    (mul_nonneg (sub_nonneg.mpr S.small.le) S.tangent)

theorem span_bound {x y : ℝ} (S : Section) (hx : |x| ≤ J.J) (hy : |y| ≤ J.H) :
    |spanPhase S.M x y| ≤ S.span J := by
  unfold span spanPhase
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr S.small),
    abs_of_nonneg (add_nonneg zero_le_one S.nonneg)]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr S.small.le))
    (mul_le_mul_of_nonneg_left hy (add_nonneg zero_le_one S.nonneg))

theorem phase_range {A Z : ℝ} (hs : S.state S.M A Z) :
    |phase S.M A Z| ≤ S.phaseCap := phase_bound S.nonneg S.small hs.2.1 hs.2.2

theorem phase_small (hc : S.calibrated J k) : 2 * k * S.phaseCap ≤ 1 / 2 :=
  (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (S.span_nonneg J))
    (mul_nonneg (by norm_num) hc.1.le)).trans hc.2.2

theorem span_small (hc : S.calibrated J k) : 2 * k * S.span J ≤ 1 / 2 :=
  (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right S.phase_nonneg)
    (mul_nonneg (by norm_num) hc.1.le)).trans hc.2.2

theorem endpoint_gap (hc : S.calibrated J k) (hw : 0 < S.span J) :
    0 < gain S.M * (1 - cos (2 * k * S.span J)) := by
  have hk := hc.1
  exact mul_pos S.gain_pos (lt_of_lt_of_le (by positivity)
    (wave_floor hk hw.le (span_small hc)).1)

end Section

end Fusion.Geometry
