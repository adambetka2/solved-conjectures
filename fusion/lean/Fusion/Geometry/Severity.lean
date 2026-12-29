module

public import Fusion.Geometry.Routing
public import Fusion.Geometry.Decision

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Transport

namespace Limits

variable {B : Limits} {l r q x y : ℝ} {d : Delivery}

theorem severity_safe (B : Limits) (d : Delivery) : B.safe d ↔ B.severity d ≤ 0 := by
  rw [safe_iff, severity, max_le_iff, max_le_iff, max_le_iff, sub_nonpos, sub_nonpos,
    sub_nonpos, sub_nonpos, div_le_one B.alpha_pos, div_le_one B.alpha_pos,
    div_le_one B.gamma_pos, β, le_min_iff]
  constructor
  · rintro ⟨hl, hr, hw, hc⟩
    exact ⟨⟨hl, hr⟩, hw, by linarith [d.total]⟩
  · rintro ⟨⟨hl, hr⟩, hw, hc⟩
    exact ⟨hl, hr, hw, by linarith [d.total]⟩

theorem severity_bound (h : B.route l r q d) : B.severity d ≤ B.robust l r q := by
  obtain ⟨hl, hr, hq⟩ := routed_bounds h
  exact max_le_max (max_le_max (sub_le_sub_right (div_le_div_of_nonneg_right hl B.alpha_pos.le) _)
    (sub_le_sub_right (div_le_div_of_nonneg_right hr B.alpha_pos.le) _))
    (max_le_max (sub_le_sub_right (div_le_div_of_nonneg_right hq B.gamma_pos.le) _)
      (by linarith [d.total]))

theorem hot_mono (B : Limits) : Monotone B.hot :=
  fun _ _ h => sub_le_sub_right
    (div_le_div_of_nonneg_right (min_le_min le_rfl (add_le_add_left h _)) B.alpha_pos.le) _

theorem leak_mono (B : Limits) : Monotone B.leak := by
  intro q q' h
  have he := min_le_min (le_refl (1 : ℝ)) (add_le_add_left h B.redistribution)
  exact max_le_max (sub_le_sub_right (div_le_div_of_nonneg_right he B.gamma_pos.le) _)
    (sub_le_sub_right (add_le_add_right he _) _)

theorem baseline_mono (B : Limits) : Monotone B.baseline := by
  intro x y h
  exact max_le_max (B.hot_mono (by linarith)) le_rfl

theorem severity_attained (B : Limits) (hl : 0 ≤ l) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hb : l + r + q = 1) : ∃ d : Delivery, B.route l r q d ∧ B.robust l r q ≤ B.severity d := by
  unfold robust
  rcases le_total (max (B.hot l) (B.hot r)) (B.leak q) with h | h
  · rw [max_eq_right h]
    obtain ⟨f, hz, hg⟩ := B.worst_left hq hr hl (by linarith)
    refine ⟨⟨f.wall, f.right, f.left, f.wall_nonneg, f.right_nonneg, f.left_nonneg,
      by linarith [f.total]⟩, ⟨hz.2.2, hz.2.1, hz.1⟩, le_max_of_le_right ?_⟩
    simp only [leak, ← hg]
    exact max_le_max le_rfl (by linarith [f.total])
  rw [max_eq_left h]
  rcases le_total (B.hot l) (B.hot r) with hm | hm
  · rw [max_eq_right hm]
    obtain ⟨e, hy, hf⟩ := B.worst_left hr hl hq (by linarith)
    refine ⟨⟨e.right, e.left, e.wall, e.right_nonneg, e.left_nonneg, e.wall_nonneg,
      by linarith [e.total]⟩, ⟨hy.2.1, hy.1, hy.2.2⟩, le_max_of_le_left (le_max_of_le_right ?_)⟩
    simp [hot, hf]
  rw [max_eq_left hm]
  obtain ⟨d, hd, he⟩ := B.worst_left hl hr hq hb
  refine ⟨d, hd, le_max_of_le_left (le_max_of_le_left ?_)⟩
  simp [hot, he]

end Limits

theorem routed_loss : LossTarget := by
  intro B
  refine ⟨B.severity_safe, ?_⟩
  intro l r q hl hr hq hb
  obtain ⟨d, hd, hu⟩ := B.severity_attained hl hr hq hb
  refine ⟨⟨d, hd, hu.antisymm (Limits.severity_bound hd)⟩, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  exact Limits.severity_bound he

end Fusion.Geometry
