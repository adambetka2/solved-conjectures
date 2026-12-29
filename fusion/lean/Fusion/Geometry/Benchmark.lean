module

public import Fusion.Geometry.Envelope
public import Fusion.Geometry.Noise

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set

namespace Access

theorem long_rail {S : Section} (J : Access) (ht : S.T = 0)
    (hh : S.L * (1 + S.M ^ 2) ^ 2 ≤ 2 * J.H * (1 - S.M ^ 2)) : J.railTest S := by
  have hm : 0 < 1 - S.M ^ 2 := by nlinarith [S.nonneg, S.small]
  have hl := S.lever
  rcases J.localNoise.eq_or_lt with hn | hn
  · have hp : 0 < 2 * J.H * (1 - S.M ^ 2) := lt_of_lt_of_le (by positivity) hh
    exact .inl ⟨hn.symm, by linarith [pos_of_mul_pos_left hp hm.le]⟩
  refine .inr ⟨hn, by simpa [ht] using hh, ?_⟩
  obtain ⟨hc, hc'⟩ := J.cutoff_bounds S
  have he := Section.slope_bound (S := S) (neg_le_neg hc')
    ((neg_nonpos.mpr hc).trans S.nonneg) le_rfl
  rw [shear_neg] at he
  rw [ht, sub_zero, add_zero]
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < (1 + S.M ^ 2) ^ 2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left he J.height,
    mul_le_mul_of_nonneg_right hh (add_nonneg S.nonneg hc)]

end Access

theorem finite_separation : BenchmarkTarget := by
  intro P S H r hf hp ht hr hw hi hh power area wallArea wallAverage capture δ η
    hpower harea hwall hlimit hcapture hδ hη
  obtain ⟨B, hb, ha, hw', hl, hc, he, hα, h₀, h₁⟩ :=
    Limits.separating_limits hpower harea hwall hlimit hcapture (Pulse.one_positive hf hp ht hr)
  obtain ⟨ζ, hζ, hf', hu⟩ := Pulse.noise_margin hw ht h₀ P
  let ξ := min (-B.baseline (P.railCeiling S ζ)) (B.baseline (P.oneFloor S 0 r))
  have hξ : 0 < ξ := lt_min (neg_pos.mpr hu) h₁
  obtain ⟨D, rfl, hd, hη', hbox, hclear, hlow, hhigh⟩ :=
    finite_envelope P S B δ η ξ hf hδ hη hξ
  refine ⟨D, B, ζ, rfl, hd, hη', hb, ha, hw', hl, hc, he, hα, hζ, ?_⟩
  intro J hj hH hs
  have hn : 0 ≤ J.total := add_nonneg J.shared J.localNoise
  have hready : S.ready J r := by
    refine ⟨hr, hj, ?_, hi.trans (le_add_of_nonneg_right hn), J.long_rail ht ?_⟩
    · unfold Section.wide
      rw [hH]
      linarith
    · rwa [hH]
  apply diagnostic_separation D S B J r hbox (Hardware.clear_of_spacious hclear) hready
  have hκ := (Pulse.ratio_positive S).le
  constructor
  · have hc' : D.P.railCeiling S J.total ≤ D.P.railCeiling S ζ :=
      mul_le_mul_of_nonneg_left (D.P.scale_mono
        (add_nonneg hn (mul_nonneg S.tangent S.nonneg)) (add_le_add_left hs _)) hκ
    have hu' := hhigh.trans_le (min_le_left _ _)
    linarith [B.baseline_mono hc']
  · have hc' : D.P.oneFloor S 0 r ≤ D.P.oneFloor S J.total r :=
      div_le_div_of_nonneg_right (D.P.scale_mono (add_nonneg le_rfl (S.obstruction_nonneg r))
        (add_le_add_left hn _)) hκ
    exact (hlow.trans_le (min_le_right _ _)).trans_le (B.baseline_mono hc')

end Fusion.Geometry
