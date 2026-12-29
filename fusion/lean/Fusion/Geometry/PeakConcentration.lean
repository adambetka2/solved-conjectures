module

public import Fusion.Geometry.ThermalGap

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open Strip

theorem thermal_focus : ThermalFocusTarget := by
  intro B m₀ hm
  let L := min (min (gapFactor B) (bandFactor B)) (min (m₀/4096) (1/256))
  have hg := gapFactor_pos B
  have hd := bandFactor_pos B
  have hl : 0 < L := by unfold L; positivity
  have hu : 0 < peakFactor m₀ := by unfold peakFactor; positivity
  refine ⟨L,peakFactor m₀,hl,hu,?_⟩
  intro c k θ a
  refine ⟨a.unique_peak hm,?_,?_⟩
  · intro t₀ ht
    refine ⟨fun t => ?_,fun t r hr => ?_,fun r hr => a.peak_envelope hm ht hr,fun x => ?_⟩
    · have he : L ≤ gapFactor B := (min_le_left _ _).trans (min_le_left _ _)
      exact (mul_le_mul_of_nonneg_right he (peak_nonneg c k (abs_nonneg _))).trans
        (a.inlet_gap hm ht t)
    · have he : L ≤ bandFactor B := (min_le_left _ _).trans (min_le_right _ _)
      exact (mul_le_mul_of_nonneg_right he (peak_nonneg c k hr.le)).trans
        (a.deficit hm ht t hr)
    · have he : L ≤ m₀/4096 := (min_le_right _ _).trans (min_le_left _ _)
      exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans (a.avoidance hm ht x)
  intro z r hz hr
  have he : L ≤ 1/256 := (min_le_right _ _).trans (min_le_right _ _)
  exact (mul_le_mul_of_nonneg_right he (local_nonneg _ _ _ hr)).trans (a.local_gain hm hz hr)

end Fusion.Geometry
