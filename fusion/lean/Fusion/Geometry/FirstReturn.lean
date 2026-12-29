module

public import Fusion.Geometry.PlateSlope

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real

namespace Hardware

variable {K V k A Z u s : ℝ} {S : Section} {D : Hardware}

theorem slope_control (hk : k ∈ Ioc 0 K) (ht : S.state S.M A Z)
    (hu : |u| ≤ S.I) (hs : |s| = 1) (hp : D.planeError S K V < D.planeDistance S) :
    D.registered S K V (Magnet.mk k S.M A Z u) s := by
  let B := Magnet.mk k S.M A Z u
  let ψ := B.register D.C.D D.P.R s
  have hd (y : ℝ) : HasDerivAt ψ (s * (1 + S.M ^ 2) * B.U (s * D.C.D) y / D.P.R) y :=
    B.register_rate y hk.1 D.C.D D.P.R s
  have hh (y : ℝ) (hy : y ∈ D.slab K V B s) :
      deriv ψ y ∈ Icc (D.lowerSlope S K V) (D.upperSlope S K V) := by
    have hg := abs_le.mp (field_bound hk ht hu hs hy)
    rw [(hd y).deriv]
    constructor <;> apply div_le_div_of_nonneg_right _ D.P.span.le <;>
      rcases (abs_eq zero_le_one).mp hs with rfl|rfl <;> unfold B <;> linarith
  refine ⟨div_pos (sub_pos.mpr hp) D.P.span, fun y hy => ⟨hd y,hh y hy⟩,?_⟩
  intro y hy z hz hyz
  have hc : ContinuousOn ψ (D.slab K V B s) := fun t _ => (hd t).continuousAt.continuousWithinAt
  have he : DifferentiableOn ℝ ψ (interior (D.slab K V B s)) := fun t _ =>
    (hd t).differentiableAt.differentiableWithinAt
  have hv : Convex ℝ (D.slab K V B s) := convex_Icc _ _
  exact ⟨hv.mul_sub_le_image_sub_of_le_deriv hc he (fun t h => (hh t (interior_subset h)).1)
    y hy z hz hyz,
    hv.image_sub_le_mul_sub_of_deriv_le hc he (fun t h => (hh t (interior_subset h)).2)
      y hy z hz hyz⟩

end Hardware

theorem physical_arrival : ArrivalTarget := by
  intro D S K V hb k hk A Z u s ht hu hs
  exact ⟨Hardware.reception hb hk ht hu hs,Hardware.slope_control hk ht hu hs⟩

end Fusion.Geometry
