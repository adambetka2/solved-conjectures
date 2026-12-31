module

public import Fusion.Geometry.Orientation

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Section

open Real Set

variable {S : Section} {J : Access} {k A Z : ℝ} {p : Scan}

theorem centered_signal (k m A Z x y : ℝ) :
    let B := Magnet.mk k m A Z 0
    B.U x y + B.U (-x) (-y) - 2 * B.U 0 0 =
      wave k (phase m A Z) * (gain m * (cos (2 * k * spanPhase m x y) - 1)) := by
  have hm : spanPhase m (-x) (-y) = -spanPhase m x y := by unfold spanPhase; ring
  have hn : spanPhase m 0 0 = 0 := by simp [spanPhase]
  simp only [Magnet.U, normalField, bow, hm, hn, zero_add, wave, mul_add, mul_neg,
    sin_add, cos_neg, sin_neg]
  ring

theorem signal_error (hc : S.calibrated J k) (hw : 0 < S.span J) (hr : S.records J k p A Z) :
    |S.threeSignal J k p - wave k (phase S.M A Z)| ≤
      4 * J.N / (gain S.M * (1 - cos (2 * k * S.span J))) := by
  obtain ⟨e,_,h⟩ := hr
  have hu : |(0:ℝ)| ≤ S.I := by simpa using S.reach
  have h₀ := abs_le.mp (h 0 0 0 (by simpa using J.width) (by simpa using J.height) hu)
  have h₁ := abs_le.mp (h J.J J.H 0 (abs_of_nonneg J.width).le (abs_of_nonneg J.height).le hu)
  have h₂ := abs_le.mp (h (-J.J) (-J.H) 0 (by rw [abs_neg,abs_of_nonneg J.width])
    (by rw [abs_neg,abs_of_nonneg J.height]) hu)
  have hp := endpoint_gap hc hw
  have hq : gain S.M * (cos (2 * k * S.span J) - 1) =
      -(gain S.M * (1 - cos (2 * k * S.span J))) := by ring
  have hn : gain S.M * (cos (2 * k * S.span J) - 1) ≠ 0 := by rw [hq]; exact neg_ne_zero.mpr hp.ne'
  rw [threeSignal, div_sub' hn, abs_div, show |gain S.M * (cos (2 * k * S.span J) - 1)| =
      gain S.M * (1 - cos (2 * k * S.span J)) by rw [hq,abs_neg,abs_of_pos hp],
    mul_comm _ (wave _ _), span, ← centered_signal]
  apply div_le_div_of_nonneg_right _ hp.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem origin_signal (S : Section) (k A Z : ℝ) :
    S.M * S.L + multiplier S.M * (Magnet.mk k S.M A Z 0).U 0 0 -
      offsetGain S.M * wave k (phase S.M A Z) + phase S.M A Z / 2 =
        S.demand S.M A Z := by
  have hh := sub_pos.mpr S.small
  simp only [Magnet.U, normalField, spanPhase, mul_zero, add_zero, zero_add, sub_zero, bow,
    gain, multiplier, offsetGain, demand, phase]
  field_simp
  ring

theorem center_error (hr : S.records J k p A Z) :
    |p 0 0 0 - (Magnet.mk k S.M A Z 0).U 0 0| ≤ J.total := by
  obtain ⟨e,he,h⟩ := hr
  have hh := abs_le.mp (h 0 0 0 (by simpa using J.width)
    (by simpa using J.height) (by simpa using S.reach))
  unfold Access.total
  exact abs_le.mpr ⟨by linarith [abs_le.mp he], by linarith [abs_le.mp he]⟩

theorem multiplier_pos (S : Section) : 0 < multiplier S.M := by
  unfold multiplier
  exact div_pos (by positivity) (sub_pos.mpr S.small)

theorem offset_pos (S : Section) : 0 < offsetGain S.M := by
  have := S.nonneg
  have := sub_pos.mpr S.small
  unfold offsetGain
  positivity

theorem triple_residual (hc : S.calibrated J k) (hw : 0 < S.span J)
    (hs : S.state S.M A Z) (hr : S.records J k p A Z) :
    |S.demand S.M A Z - S.threeEstimate J k p| ≤ S.threeError J k := by
  have hv := signal_error hc hw hr
  have hn := center_error hr
  have hi := recover_phase (v := S.threeSignal J k p) hc.1
    ((mul_le_mul_of_nonneg_left (phase_range hs)
      (mul_nonneg (by norm_num) hc.1.le)).trans (phase_small hc))
  have hi' := abs_le.mp (hi.trans (mul_le_mul_of_nonneg_left hv zero_le_two))
  have hm := mul_le_mul_of_nonneg_left hn S.multiplier_pos.le
  rw [← abs_of_pos S.multiplier_pos, ← abs_mul, abs_of_pos S.multiplier_pos] at hm
  have hq := mul_le_mul_of_nonneg_left hv S.offset_pos.le
  rw [← abs_of_pos S.offset_pos, ← abs_mul, abs_of_pos S.offset_pos] at hq
  rw [← S.origin_signal k A Z,threeEstimate,threeError,mul_div_assoc]
  exact abs_le.mpr ⟨by linarith only [hi', abs_le.mp hm, abs_le.mp hq],
    by linarith only [hi', abs_le.mp hm, abs_le.mp hq]⟩

theorem triple_upper (hc : S.calibrated J k) (hw : 0 < S.span J) :
    0 ≤ S.threeError J k ∧
    S.threeError J k ≤ multiplier S.M * J.total +
      (offsetGain S.M + 1) * (8 * J.N) / (gain S.M * (k * S.span J) ^ 2) := by
  have hn := J.localNoise
  have ht : 0 ≤ J.total := add_nonneg J.shared hn
  have hk := hc.1
  have hp := endpoint_gap hc hw
  have hg := S.gain_pos
  have hm := S.multiplier_pos
  have hq := S.offset_pos
  unfold threeError
  refine ⟨by positivity, add_le_add le_rfl ?_⟩
  have hh := mul_le_mul_of_nonneg_left (wave_floor hk hw.le (span_small hc)).1 hg.le
  rw [div_le_div_iff₀ hp (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (offsetGain S.M + 1) * (8 * J.N) by positivity)]

end Fusion.Geometry.Section

namespace Fusion.Geometry

open Set

theorem sensor_rotation : RotationTarget := by
  intro S J k hc
  refine ⟨?_,?_,?_⟩
  · intro E u he
    rw [Section.stroke]
    change S.demand S.M S.F S.T - E ≤ |u|
    linarith [(abs_le.mp he).2,le_abs_self u]
  · rintro _ rfl
    exact Section.rotated_solution hc
  · rintro hw _ rfl
    have hu := Section.triple_upper hc hw
    refine ⟨hu.1,hu.2,fun hi => ⟨fun _ => trim_range hi.1 _,?_⟩⟩
    exact fun _ _ _ hs hr => Section.stroke_error hi.1 hs (Section.triple_residual hc hw hs hr)

end Fusion.Geometry
