module

public import Fusion.Geometry.Window

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set

namespace Plate

variable {C : Plate} {R K K' a m N Z N' Z' s t z w α β : ℝ}

theorem mix_product (hR : C.δ < R) (hz : C.product R K a z) (hw : C.product R K' a w)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β = 1) :
    C.product R (α * K + β * K') a (α * z + β * w) := by
  let H := (C.Q - C.η) * (R + C.δ)
  let x := z - C.η
  let y := w - C.η
  let u := K + a * z + C.δ
  let v := K' + a * w + C.δ
  have hx : 0 < x := sub_pos.mpr hz.1
  have hy : 0 < y := sub_pos.mpr hw.1
  have hu : H ≤ x * u := hz.2
  have hv : H ≤ y * v := hw.2
  have hH : 0 < H := mul_pos (sub_pos.mpr C.margin)
    (add_pos_of_pos_of_nonneg (C.growing.trans_lt hR) C.growing)
  have hc : 2 * H ≤ x * v + y * u := by
    apply le_of_mul_le_mul_left _ (mul_pos hx hy)
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg y),
      mul_le_mul_of_nonneg_left hv (sq_nonneg x), mul_nonneg hH.le (sq_nonneg (x-y))]
  refine ⟨convex_Ioi (𝕜 := ℝ) C.η hz.1 hw.1 hα hβ h, ?_⟩
  have he : α * z + β * w - C.η = α * x + β * y := by
    unfold x y
    linear_combination C.η * h
  have hf : α * K + β * K' + a * (α * z + β * w) + C.δ = α * u + β * v := by
    unfold u v
    linear_combination -C.δ * h
  rw [he, hf]
  change H ≤ _
  calc
    H = (α + β) ^ 2 * H := by rw [h]; ring
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg α),
        mul_le_mul_of_nonneg_left hv (sq_nonneg β), mul_le_mul_of_nonneg_left hc (mul_nonneg hα hβ)]

theorem mix_room (hR : C.δ < R) (hc : C.room R m N Z) (hc' : C.room R m N' Z')
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β = 1) :
    C.room R m (α * N + β * N') (α * Z + β * Z') := by
  intro s hs
  have hk : C.plane m (α * N + β * N') (α * Z + β * Z') s =
      α * C.plane m N Z s + β * C.plane m N' Z' s := by
    unfold plane shift
    linear_combination -((1 + m ^ 2) * C.D) * h
  rw [hk]
  refine ⟨convex_Ioi (𝕜 := ℝ) (R + |m| * C.Q) (hc s hs).1 (hc' s hs).1 hα hβ h, ?_⟩
  intro t ht
  obtain ⟨z, hz, he, hp⟩ := (hc s hs).2 t ht
  obtain ⟨w, hw, hf, hq⟩ := (hc' s hs).2 t ht
  refine ⟨α * z + β * w, convex_Iic (𝕜 := ℝ) C.Q hz hw hα hβ h, ?_,
    mix_product hR hp hq hα hβ h⟩
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left he hα) (mul_le_mul_of_nonneg_left hf hβ))
  apply le_of_eq
  unfold edge
  linear_combination (C.B - t * (m * (s * C.D))) * h

theorem convex_capture (hR : C.δ < R) (m : ℝ) : Convex ℝ {p : ℝ × ℝ | C.captures R m p.1 p.2} := by
  intro p hp q hq α β hα hβ h
  exact catches hR (mix_room hR ((room_iff hR).mp ((capture_iff hR).mp hp))
    ((room_iff hR).mp ((capture_iff hR).mp hq)) hα hβ h)

end Plate

theorem first_contact : ContactTarget := by
  refine ⟨Plate.chart_inverse, ?_⟩
  intro C R hR
  exact ⟨fun _ ht => C.extreme_ray R ht, fun _ _ _ =>
    ⟨(Plate.capture_iff hR).trans (Plate.corners_iff hR).symm, Plate.corners_iff hR,
      Plate.room_iff hR⟩, Plate.convex_capture hR⟩

end Fusion.Geometry
