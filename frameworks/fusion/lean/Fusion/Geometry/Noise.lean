module

public import Fusion.Geometry.Scale

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set Real Filter Topology

namespace Pulse

variable {P : Pulse} {S : Section} {B : Limits} {H r : ℝ}

theorem tilted_floor (hr : r ∈ Ioo 0 S.M) (hT : S.T = 0) :
    0 < S.obstruction r ∧ S.obstruction r ≤ S.L * S.M := by
  have hm := hr.1.trans hr.2
  have hl := S.lever
  constructor
  · apply lt_max_of_lt_right
    apply div_pos _ (add_pos (shear_pos hm) (shear_pos hr.1))
    rw [hT, add_zero, sub_zero, shear, shear]
    have h₁ := hr.1
    field_simp
    have hu := mul_pos (mul_pos (mul_pos hl hm) h₁) (sub_pos.mpr
      (pow_lt_pow_left₀ hr.2 h₁.le (by norm_num : (2 : ℕ) ≠ 0)))
    linarith
  · obtain ⟨t, ht, he⟩ := Section.obstruction_at hr 0
    rw [hT, zero_mul, zero_add, Section.offset, zero_mul, sub_zero,
      abs_of_nonneg (mul_nonneg hl.le ht.1)] at he
    exact he.trans (mul_le_mul_of_nonneg_left ht.2 hl.le)

theorem one_positive (hf : P.fits S) (hp : P.p = 1 ∨ P.p = 2)
    (hT : S.T = 0) (hr : r ∈ Ioo 0 S.M) :
    P.oneFloor S 0 r ∈ Ioc 0 1 := by
  obtain ⟨h₁, h₂⟩ := tilted_floor hr hT
  have hn := ratio_positive S
  rw [oneFloor, zero_add]
  refine ⟨div_pos (scale_pos hp h₁) hn, (div_le_one hn).mpr (le_trans ?_ (ratio_ge S))⟩
  apply thick_le_one P.p P.layer_pos P.span P.thickness
  rw [abs_of_pos h₁]
  unfold fits cap Section.extreme at hf
  rw [hT] at hf
  linarith [S.normal, S.reach, P.width]

theorem noise_margin (hf : H * shear S.M < S.F) (hT : S.T = 0)
    (hb : B.baseline 0 < 0) (P : Pulse) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ + H * shear S.M < S.F ∧ B.baseline (P.railCeiling S ζ) < 0 := by
  have hc : Continuous (fun t => B.baseline (P.railCeiling S t)) := by
    have hs := P.scale_continuous
    unfold Limits.baseline Limits.hot railCeiling
    fun_prop
  have h₀ : B.baseline (P.railCeiling S 0) < 0 := by
    simpa [railCeiling, hT, scale, thick_zero] using hb
  have he : ∀ᶠ t : ℝ in 𝓝 0, B.baseline (P.railCeiling S t) < 0 :=
    hc.continuousAt.eventually (gt_mem_nhds h₀)
  obtain ⟨ε, hε, ht⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨ζ, hζ, hl⟩ := exists_between (lt_min hε (sub_pos.mpr hf))
  exact ⟨ζ, hζ, lt_sub_iff_add_lt.mp (lt_min_iff.mp hl).2,
    ht (by rw [Real.dist_eq, sub_zero, abs_of_pos hζ]; exact (lt_min_iff.mp hl).1)⟩

end Pulse

namespace Limits

theorem separating_limits {power area wallArea wallAverage capture v : ℝ} (hp : 0 < power)
    (ha : 0 < area) (hw : 0 < wallArea) (hm : 0 < wallAverage)
    (hc : capture ∈ Ioo 0 1) (hv : v ∈ Ioc 0 1) :
    ∃ B : Limits, B.power = power ∧ B.area = area ∧ B.wallArea = wallArea ∧
      B.wallAverage = wallAverage ∧ B.capture = capture ∧ 0 < B.redistribution ∧ B.α < 1 ∧
        B.baseline 0 < 0 ∧ 0 < B.baseline v := by
  let a := (2 + v) / 4
  let g := wallArea * wallAverage / power
  let e := min (v / 8) (min (g / 2) ((1 - capture) / 2))
  have hg : 0 < g := by unfold g; positivity
  have ha₀ : 0 < a := by unfold a; linarith [hv.1]
  have ha₁ : a < 1 := by unfold a; linarith [hv.2]
  have he : 0 < e := lt_min (by linarith [hv.1]) (lt_min (by positivity) (by linarith [hc.2]))
  have h₁ : e ≤ v / 8 := min_le_left _ _
  have h₂ : e ≤ g / 2 := min_le_of_right_le (min_le_left _ _)
  have h₃ : e ≤ (1 - capture) / 2 := min_le_of_right_le (min_le_right _ _)
  let B : Limits := ⟨power, area, wallArea, a * power / area, wallAverage, capture, e,
    hp, ha, hw, by positivity, hm, ⟨hc.1, hc.2.le⟩, he.le⟩
  have hB : B.α = a := by
    change area * (a * power / area) / power = a
    field_simp
  refine ⟨B, rfl, rfl, rfl, rfl, rfl, he, by rwa [hB], ?_, ?_⟩
  · rw [baseline, hot, leak, hB, max_lt_iff, max_lt_iff, sub_neg, sub_neg, sub_neg,
      div_lt_one ha₀, div_lt_one B.gamma_pos]
    change min 1 ((1 + 0) / 2 + e) < a ∧ min 1 (0 + e) < g ∧ capture + min 1 (0 + e) < 1
    unfold a
    exact ⟨min_lt_of_right_lt (by linarith [hv.1]), min_lt_of_right_lt (by linarith),
      by linarith [min_le_right (1 : ℝ) (0 + e)]⟩
  · apply lt_max_of_lt_left
    rw [hot, hB, sub_pos, one_lt_div ha₀]
    exact lt_min ha₁ (by change a < (1 + v) / 2 + e; unfold a; linarith [hv.1])

end Limits

end Fusion.Geometry
