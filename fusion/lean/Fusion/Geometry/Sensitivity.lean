module

public import Fusion.Geometry.PhaseRange

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Real Set

namespace Section

variable {S : Section} {J : Access} {k : ℝ}

theorem dipole_signal (S : Section) (k v : ℝ) :
    mismatch k S.M 0 S.T v =
      let t := (1 - S.M) * S.T
      gain S.M * (t - wave k t + wave k t * (1 - cos (2 * k * v))) / 2 := by
  rw [mismatch, show phase S.M 0 S.T = -((1 - S.M) * S.T) by simp [phase],wave_odd]
  dsimp only
  ring

theorem dipole_small (hc : S.calibrated J k) :
    2 * k * ((1 - S.M) * S.T) ≤ 1 / 2 := by
  have hn := mul_nonneg (add_nonneg zero_le_one S.nonneg) S.normal
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn)
    (mul_nonneg (by norm_num) hc.1.le)) (phase_small hc)

theorem hidden_normal (hc : S.calibrated J k) (hn : S.cubicNoise J k ≤ J.N) :
    S.collision J k 0 S.T := by
  let t := (1 - S.M) * S.T
  let W := S.span J
  have ht : 0 ≤ t := mul_nonneg (sub_nonneg.mpr S.small.le) S.tangent
  have hw := S.span_nonneg J
  have hl := wave_loss hc.1 ht
  have h₀ : 0 ≤ wave k t := le_trans (by positivity) (wave_lower hc.1 ht (dipole_small hc))
  have hg := S.gain_pos
  have h (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ W) : |mismatch k S.M 0 S.T v| ≤ J.N := by
    have hh := wave_floor hc.1 hv (le_trans
      (mul_le_mul_of_nonneg_left hv' (mul_nonneg (by norm_num) hc.1.le)) (span_small hc))
    have hu : wave k t * (1 - cos (2 * k * v)) ≤ t * (2 * (k * W) ^ 2) := by
      have hk := hc.1
      have hp := sub_nonneg.mpr (cos_le_one (2*k*v))
      have ht' := sub_nonneg.mp hl.1
      exact mul_le_mul ht' (hh.2.trans (by gcongr)) hp ht
    rw [dipole_signal]
    change |gain S.M * (t - wave k t + wave k t * (1 - cos (2 * k * v))) / 2| ≤ J.N
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hg.le (add_nonneg hl.1
      (mul_nonneg h₀ (sub_nonneg.mpr (cos_le_one _))))) (by norm_num))]
    apply le_trans _ hn
    change _ ≤ gain S.M * k ^ 2 * (t ^ 3 / 3 + t * W ^ 2)
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hl.2 hu) hg.le]
  exact collision_bias.mpr ⟨0,by simpa using J.shared,by simpa using h 0 le_rfl hw,
    by simpa using h W hw le_rfl⟩

theorem precision_floor (hc : S.calibrated J k) (hj : S.collision J k 0 S.T) :
    gain S.M * ((1 - S.M) * S.T) * k ^ 2 * S.span J ^ 2 / 16 ≤ J.N := by
  let t := (1 - S.M) * S.T
  have ht : 0 ≤ t := mul_nonneg (sub_nonneg.mpr S.small.le) S.tangent
  have hw := wave_lower hc.1 ht (dipole_small hc)
  have he := (wave_floor hc.1 (S.span_nonneg J) (span_small hc)).1
  have h := (abs_le.mp hj.2.2).2
  rw [dipole_signal, dipole_signal] at h
  simp only [mul_zero,cos_zero] at h
  have hb := mul_le_mul_of_nonneg_left
    (mul_le_mul hw he (by positivity) (le_trans (by positivity) hw)) S.gain_pos.le
  unfold t at hb
  linarith only [h,hb]

end Section

theorem calibrated_scan : ScanTarget := by
  intro S J k hc
  exact ⟨fun _ _ _ => Section.opposite_records hc,
    fun hw _ _ => ⟨Section.scan_limit hc,Section.scan_steer hc hw⟩,
    Section.hidden_normal hc,Section.precision_floor hc⟩

end Fusion.Geometry
