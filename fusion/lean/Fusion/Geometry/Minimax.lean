module

public import Fusion.Geometry.Costs
public import Fusion.Geometry.Values

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set

namespace Hardware

variable {D : Hardware} {S : Section} {B : Limits} {X : Options S} {z : ℝ}

theorem upper_bounds (hz : z ∈ D.idealBounds B X) : z + D.upperCost S B ∈ D.bounds B X := by
  obtain ⟨E, hE, h⟩ := hz
  refine ⟨E, hE, ?_⟩
  intro p hp
  obtain ⟨ha, he⟩ := h p hp
  refine ⟨ha, ?_⟩
  intro c K F d ho
  exact (Limits.severity_bound ho.2.2).trans
    ((pointwise B ho.1 ho.2.1).2.trans (add_le_add_left he _))

theorem lower_bounds (hb : D.box S) (hz : z ∈ D.bounds B X) :
    z + D.lowerCost S B ∈ D.idealBounds B X := by
  obtain ⟨E, hE, h⟩ := hz
  refine ⟨E, hE, ?_⟩
  intro p hp
  obtain ⟨ha, he⟩ := h p hp
  obtain ⟨c, hc⟩ := matching_cell hb p.state p.current
  obtain ⟨K, F, hf⟩ := D.exists_solution p.m c
  obtain ⟨d, hd, hu⟩ := B.severity_attained (load_nonneg F.plus) (load_nonneg F.minus)
    F.escape_nonneg (Flux.balance hf.2.2)
  exact ⟨ha, sub_le_iff_le_add.mp ((pointwise B hc hf).1.trans
    (hu.trans (he c K F d ⟨hc, hf, hd⟩)))⟩

theorem ideal_nonempty (B : Limits) (hb : D.box S) (ha : D.available X) :
    (D.idealBounds B X).Nonempty := by
  obtain ⟨E, hE, h⟩ := ha.2
  exact ⟨B.baseline 1, E, hE, fun p hp => ⟨h p hp,
    B.baseline_mono (Pulse.loss_le_one hb.1 p.state p.current)⟩⟩

theorem ideal_floor (ha : D.available X) (hz : z ∈ D.idealBounds B X) : B.leak 0 ≤ z := by
  obtain ⟨E, hE, h⟩ := hz
  obtain ⟨p, hp⟩ := ha.1 E hE
  exact (le_max_right _ _).trans (h p hp).2

theorem nonempty_bounds (B : Limits) (hb : D.box S) (ha : D.available X) :
    (D.bounds B X).Nonempty := by
  obtain ⟨_, hz⟩ := ideal_nonempty B hb ha
  exact ⟨_, upper_bounds hz⟩

theorem bounded_bounds (B : Limits) (hb : D.box S) (ha : D.available X) :
    BddBelow (D.bounds B X) :=
  ⟨B.leak 0 - D.lowerCost S B, fun _ hz =>
    sub_le_iff_le_add.mpr (ideal_floor ha (lower_bounds hb hz))⟩

theorem minimax_estimate (B : Limits) (hb : D.box S) (ha : D.available X) :
    D.comparison B X - D.lowerCost S B ≤ D.value B X ∧
      D.value B X ≤ D.comparison B X + D.upperCost S B := by
  have hi : BddBelow (D.idealBounds B X) := ⟨_, fun _ hz => ideal_floor ha hz⟩
  constructor
  · exact le_csInf (nonempty_bounds B hb ha) fun _ hz =>
      sub_le_iff_le_add.mpr (csInf_le hi (lower_bounds hb hz))
  · rw [← sub_le_iff_le_add]
    exact le_csInf (ideal_nonempty B hb ha) fun _ hz =>
      sub_le_iff_le_add.mpr (csInf_le (bounded_bounds B hb ha) (upper_bounds hz))

end Hardware

theorem minimax_bounds : EstimateTarget := by
  intro D S B hb
  refine ⟨?_, ?_⟩
  · intro p c K F hc hf
    exact ⟨Hardware.defect_bound hc, Hardware.escape_bound hc hf, Hardware.pointwise B hc hf⟩
  · intro X ha
    exact ⟨Hardware.ideal_nonempty B hb ha, ⟨_, fun _ hz => Hardware.ideal_floor ha hz⟩,
      Hardware.nonempty_bounds B hb ha, Hardware.bounded_bounds B hb ha,
      Hardware.minimax_estimate B hb ha⟩

end Fusion.Geometry
