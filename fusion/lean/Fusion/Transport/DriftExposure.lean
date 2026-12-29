module

public import Fusion.Transport.QuarticDrift

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open CellTest Geometry

variable {S : Cell} {F : Flux S} {k θ ν : ℝ} {v : Island.Flow S}

namespace Island

theorem capacity_positive (S : Cell) (hn : 0 ≤ ν) : 0 < capacity S ν := by
  have hr := S.span
  have hq := S.depth
  unfold capacity
  positivity

theorem inset_lower (ha : admissible S k θ) (hv : limited v ν) (z : Rect S) :
    (-capacity S ν)*(z.1.val^2+z.2.val^2) ≤ moving k θ v (inset S) z := by
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  rw [inset_run,capacity]
  linarith only [length_cap ha z,drift_cap hx hy hv.1 (hv.2 z),
    mul_le_mul_of_nonneg_left (side_cap S.span S.depth ha.1.le ha.2.1 hx hy) (sq_nonneg S.a)]

theorem inset_nonneg (ha : admissible S k θ) (hn : 0 ≤ ν) : 0 ≤ S.exposureFloor k ν := by
  apply div_nonneg _ (capacity_positive S hn).le
  apply S.incident_floor ((inset_smooth S).continuous.comp (S.bent_continuous k))
  intro x hx
  obtain ⟨hl,hu⟩ := ha.2.2.2 x hx
  exact mul_nonneg (pad_range hl).1 (pad_range hu).1

end Island

open Island

theorem Flux.moving_lower (ha : Island.admissible S k θ) (hv : limited v ν)
    (hs : F.movingSteady k θ v) : S.exposureFloor k ν ≤ F.weighted := by
  obtain ⟨hi,h⟩ := hs (inset S) (inset_smooth S)
  have he := integral_mono (F.weighted_integrable.const_mul (-capacity S ν)) hi
    (inset_lower ha hv)
  rw [inset_out] at h
  rw [integral_const_mul] at he
  rw [Cell.exposureFloor,div_le_iff₀ (capacity_positive S hv.1),mul_comm]
  change -capacity S ν*F.weighted ≤ _ at he
  change bentInput S k (fun x y => inset S (x,y)) ≤ capacity S ν*F.weighted
  linarith only [h,he]

theorem drift_bounds : DriftTarget := by
  intro S k θ ν v ha hv
  exact ⟨moving_exists ha hv,fun F hs => ⟨capacity_positive S hv.1,inset_nonneg ha hv.1,
    F.moving_lower ha hv hs,fun _ => F.moving_radial ha hv hs⟩⟩

end Fusion.Transport
