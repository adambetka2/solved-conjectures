module

public import Fusion.Geometry.Delivery

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Transport

namespace Limits

variable {B : Limits} {l r q : ℝ} {d : Delivery}

theorem alpha_pos (B : Limits) : 0 < B.α := div_pos (mul_pos B.target B.thermal) B.input

theorem gamma_pos (B : Limits) : 0 < B.γ := div_pos (mul_pos B.vessel B.material) B.input

theorem beta_lt_one (B : Limits) : B.β < 1 :=
  lt_of_le_of_lt (min_le_right _ _) (sub_lt_self _ B.fraction.1)

theorem safe_iff (B : Limits) (d : Delivery) :
    B.safe d ↔ d.left ≤ B.α ∧ d.right ≤ B.α ∧ d.wall ≤ B.β := by
  unfold safe α β γ
  rw [div_le_iff₀ B.target, div_le_iff₀ B.target, div_le_iff₀ B.vessel,
    le_div_iff₀ B.input, le_div_iff₀ B.input, le_min_iff, le_div_iff₀ B.input]
  constructor <;> rintro ⟨hl, hr, hw, hc⟩ <;> exact
    ⟨by linarith, by linarith, by linarith, by linarith [d.total]⟩

theorem hotter_ideal (B : Limits) (D : ℝ) :
    B.hotter D = (1 + |D|) / (2 * B.α) - 1 := by
  have hp := B.input
  have ha := B.target
  have ht := B.thermal
  unfold hotter α
  rcases le_total 0 D with hd | hd
  · rw [abs_of_nonneg hd, max_eq_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) hp.le) ha.le)]
    field_simp
  · rw [abs_of_nonpos hd, max_eq_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) hp.le) ha.le)]
    field_simp
    ring

theorem worst_left (B : Limits) (hl : 0 ≤ l) (hr : 0 ≤ r) (hq : 0 ≤ q) (hb : l + r + q = 1) :
    ∃ d : Delivery, B.route l r q d ∧ d.left = min 1 (l + B.redistribution) := by
  let a := min 1 (l + B.redistribution) - l
  let b := min a r
  have ha : 0 ≤ a := sub_nonneg.mpr (le_min (by linarith) (le_add_of_nonneg_right B.budget))
  have hc : a ≤ B.redistribution := sub_le_iff_le_add'.mpr (min_le_right _ _)
  have he : a ≤ r + q := by
    unfold a
    linarith [min_le_left (1 : ℝ) (l + B.redistribution)]
  have hva : 0 ≤ b := le_min ha hr
  have hvb : b ≤ a := min_le_left _ _
  have hvc : b ≤ r := min_le_right _ _
  have hvd : a - b ≤ q := by
    rw [sub_le_comm]
    exact le_min (by linarith) (by linarith)
  refine ⟨⟨l + a, r - b, q - (a - b), add_nonneg hl ha, sub_nonneg.mpr hvc,
    sub_nonneg.mpr hvd, by linarith⟩, ?_, ?_⟩
  · simp only [route, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · exact add_sub_cancel _ _

theorem routed_bounds (h : B.route l r q d) :
    d.left ≤ min 1 (l + B.redistribution) ∧ d.right ≤ min 1 (r + B.redistribution) ∧
      d.wall ≤ min 1 (q + B.redistribution) := by
  obtain ⟨hl, hr, hw⟩ := h
  have ht := d.total
  have hp := d.left_nonneg
  have hm := d.right_nonneg
  have hq := d.wall_nonneg
  exact ⟨le_min (by linarith) (by linarith [(abs_le.mp hl).2]),
    le_min (by linarith) (by linarith [(abs_le.mp hr).2]),
    le_min (by linarith) (by linarith [(abs_le.mp hw).2])⟩

theorem safe_of_allowed (ha : B.allowed l r q) (h : B.route l r q d) : B.safe d := by
  obtain ⟨hl, hr, hw⟩ := routed_bounds h
  exact (B.safe_iff d).mpr ⟨hl.trans ha.1, hr.trans ha.2.1, hw.trans ha.2.2⟩

end Limits

theorem robust_delivery : RoutingTarget := by
  intro B
  refine ⟨B.hotter_ideal, ?_⟩
  intro l r q hl hr hq hb
  refine ⟨fun h => ?_, fun ha _ hd => Limits.safe_of_allowed ha hd⟩
  have hh (d : Delivery) (hd : B.route l r q d) := (B.safe_iff d).mp (h d hd)
  obtain ⟨d, hd, he⟩ := B.worst_left hl hr hq hb
  obtain ⟨e, hy, hf⟩ := B.worst_left hr hl hq (by linarith)
  obtain ⟨f, hz, hg⟩ := B.worst_left hq hr hl (by linarith)
  rw [Limits.allowed, ← he, ← hf, ← hg]
  refine ⟨(hh d hd).1, ?_, ?_⟩
  · exact (hh ⟨e.right, e.left, e.wall, e.right_nonneg, e.left_nonneg, e.wall_nonneg,
      by linarith [e.total]⟩ ⟨hy.2.1, hy.1, hy.2.2⟩).2.1
  · exact (hh ⟨f.wall, f.right, f.left, f.wall_nonneg, f.right_nonneg, f.left_nonneg,
      by linarith [f.total]⟩ ⟨hz.2.2, hz.2.1, hz.1⟩).2.2

end Fusion.Geometry
