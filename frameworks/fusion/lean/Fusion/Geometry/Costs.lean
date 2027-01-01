module

public import Fusion.Geometry.Ceilings

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set

namespace Limits

variable {B : Limits} {x y r q : ℝ}

theorem limited_step (B : Limits) (hr : 0 ≤ r) (h : x ≤ y + r) :
    min 1 (x + B.redistribution) ≤ min 1 (y + B.redistribution) + r := by
  rw [← min_add_add_right]
  exact min_le_min (le_add_of_nonneg_right hr) (by linarith)

theorem hot_step (B : Limits) (hr : 0 ≤ r) (h : x ≤ y + B.α * r) : B.hot x ≤ B.hot y + r := by
  have he := B.limited_step (mul_nonneg B.alpha_pos.le hr) h
  have hf := div_le_div_of_nonneg_right he B.alpha_pos.le
  rw [add_div, mul_div_cancel_left₀ _ B.alpha_pos.ne'] at hf
  unfold hot
  linarith

theorem leak_step (B : Limits) (hr : 0 ≤ r) (h : x ≤ y + B.γ * r)
    (h' : x ≤ y + r) : B.leak x ≤ B.leak y + r := by
  have he := B.limited_step (mul_nonneg B.gamma_pos.le hr) h
  have hf := div_le_div_of_nonneg_right he B.gamma_pos.le
  rw [add_div, mul_div_cancel_left₀ _ B.gamma_pos.ne'] at hf
  unfold leak
  rw [← max_add_add_right]
  exact max_le_max (by linarith) (by linarith [B.limited_step hr h'])

theorem robust_max (B : Limits) (x y q : ℝ) :
    B.robust x y q = max (B.hot (max x y)) (B.leak q) := by
  rw [robust, B.hot_mono.map_max]

end Limits

namespace Hardware

variable {D : Hardware} {S : Section} {B : Limits} {p : Shot S} {c : Cell}
    {K : Coefficients c} {F : Flux c}

theorem lower_nonneg (D : Hardware) (S : Section) (B : Limits) : 0 ≤ D.lowerCost S B :=
  div_nonneg (add_nonneg (div_nonneg (D.defect_nonneg S) (by norm_num)) (D.wall_nonneg S)) B.alpha_pos.le

theorem upper_nonneg (D : Hardware) (S : Section) (B : Limits) : 0 ≤ D.upperCost S B :=
  le_max_of_le_right (le_max_of_le_right (D.wall_nonneg S))

theorem hotter_bounds (hc : D.matchesCell S p.m p.A p.Z p.u c) (hf : D.solution p.m K F) :
    (1 + D.P.loss S p.m p.A p.Z p.u) / 2 ≤
      max (load F.plus) (load F.minus) + (D.defectCap S / 2 + D.wallCap S) ∧
    max (load F.plus) (load F.minus) ≤
      (1 + D.P.loss S p.m p.A p.Z p.u) / 2 + D.defectCap S / 2 := by
  have hb : load F.plus + load F.minus + F.escape = 1 := Flux.balance hf.2.2
  obtain ⟨hl, hr⟩ := abs_le.mp (estimates hc hf).2.2
  have hw := escape_bound hc hf
  have he := defect_bound hc
  unfold Pulse.loss
  constructor
  · have hs : |D.P.signed p.m (S.demand p.m p.A p.Z - p.u)| ≤
        2 * max (load F.plus) (load F.minus) + D.defectCap S + 2 * D.wallCap S - 1 :=
      abs_le.mpr ⟨by linarith [le_max_right (load F.plus) (load F.minus)],
        by linarith [le_max_left (load F.plus) (load F.minus)]⟩
    linarith
  · exact max_le (by linarith [le_abs_self (D.P.signed p.m (S.demand p.m p.A p.Z - p.u))])
      (by linarith [neg_le_abs (D.P.signed p.m (S.demand p.m p.A p.Z - p.u))])

theorem pointwise (B : Limits) (hc : D.matchesCell S p.m p.A p.Z p.u c) (hf : D.solution p.m K F) :
    B.baseline (D.P.loss S p.m p.A p.Z p.u) - D.lowerCost S B ≤
      B.robust (load F.plus) (load F.minus) F.escape ∧
    B.robust (load F.plus) (load F.minus) F.escape ≤
      B.baseline (D.P.loss S p.m p.A p.Z p.u) + D.upperCost S B := by
  have hu := D.upper_nonneg S B
  have hl := D.lower_nonneg S B
  obtain ⟨h₁, h₂⟩ := hotter_bounds hc hf
  have hw := escape_bound hc hf
  rw [B.robust_max, Limits.baseline, sub_le_iff_le_add, ← max_add_add_right, ← max_add_add_right]
  constructor
  · refine max_le_max (B.hot_step hl ?_) ((B.leak_mono F.escape_nonneg).trans
      (le_add_of_nonneg_right hl))
    rw [lowerCost, mul_div_cancel₀ _ B.alpha_pos.ne']
    exact h₁
  · have hc₁ : D.defectCap S / (2 * B.α) ≤ D.upperCost S B := le_max_left _ _
    have hc₂ : D.wallCap S / B.γ ≤ D.upperCost S B := le_max_of_le_right (le_max_left _ _)
    have hc₃ : D.wallCap S ≤ D.upperCost S B := le_max_of_le_right (le_max_right _ _)
    refine max_le_max (B.hot_step hu ?_) (B.leak_step hu ?_ ?_)
    · linarith [(div_le_iff₀ (mul_pos (by norm_num) B.alpha_pos)).mp hc₁]
    · linarith [(div_le_iff₀ B.gamma_pos).mp hc₂]
    · linarith

end Hardware

end Fusion.Geometry
