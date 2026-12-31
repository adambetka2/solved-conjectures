module

public import Fusion.Geometry.Leg

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Plate

open Set

variable {C : Plate} {R K a m N Z s t z w v : ℝ} {U Y : ℝ → ℝ}

theorem branch_limit (hR : C.δ < R) (hK : R + |a| * C.Q < K)
    (hz : C.product R K a z) (hw : w ≤ C.Q)
    (hl : (w - C.η) * (K + a * w + C.δ) ≤ (C.Q - C.η) * (R + C.δ)) : w ≤ z := by
  by_contra! h
  have hQ := C.shrinking.trans C.margin.le
  have hKQ := mul_nonneg (abs_nonneg a) hQ
  have ha := mul_le_mul_of_nonneg_right (neg_le_abs a) hQ
  have hq : (C.Q - C.η) * (R + C.δ) < (C.Q - C.η) * (K + a * C.Q + C.δ) :=
    mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr C.margin)
  have he : 0 < (C.Q - w) * (K + C.δ + a * (C.Q + w - C.η)) := by
    linarith
  have h₁ := pos_of_mul_pos_right he (sub_nonneg.mpr hw)
  have h₂ : 0 < K + C.δ + a * (z + w - C.η) := by
    rcases le_total a 0 with hn | hp
    · have he' := mul_le_mul_of_nonpos_left (h.le.trans hw) hn
      linarith
    · have hf : 0 ≤ a * (z + w - C.η) := mul_nonneg hp (by linarith [hz.1, C.shrinking])
      linarith [C.growing]
  have h₃ := mul_pos (sub_pos.mpr h) h₂
  linarith [hz.2]

theorem signed_magnitude (hs : |s| = 1) (ht : |t| = 1) (m : ℝ) :
    |s * m * t| = |m| := by rw [abs_mul, abs_mul, hs, ht, mul_one, one_mul]

theorem room_iff (hR : C.δ < R) : C.aperture R m N Z ↔ C.room R m N Z := by
  constructor
  · intro h s hs
    exact ⟨(h s hs).1, fun t ht => ⟨_, min_le_left _ _, min_le_right _ _, (h s hs).2 t ht⟩⟩
  · intro h s hs
    obtain ⟨hk, hj⟩ := h s hs
    refine ⟨hk, ?_⟩
    intro t ht
    obtain ⟨z, hz, he, hp⟩ := hj t ht
    have hu := le_min hz he
    refine ⟨hp.1.trans_le hu, ?_⟩
    rcases hu.eq_or_lt with heq | hlt
    · rw [← heq]
      exact hp.2
    · have hK : R + |s * m * t| * C.Q < C.plane m N Z s := by
        rwa [signed_magnitude hs ht]
      exact le_of_not_gt (fun hgt =>
        hlt.not_ge (branch_limit hR hK hp (min_le_left _ _) hgt.le))

theorem corners_floor (hc : C.corners R m N Z) (hs : |s| = 1) :
    R + |m| * C.Q < C.plane m N Z s := by
  have h (t : ℝ) (ht : |t| = 1) : R - s * m * (t * C.Q) < C.plane m N Z s := by
    obtain ⟨v, hv, hh, _⟩ := hc s t hs ht
    have hi := ((between_planes hs).mp (hh 1 ⟨le_rfl, hv⟩)).2
    simpa [fast, outer] using hi
  rw [← show |s * m * C.Q| = |m| * C.Q by
    rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (C.shrinking.trans C.margin.le)]]
  rw [← lt_sub_iff_add_lt', abs_lt]
  constructor <;> linarith [h 1 (by simp), h (-1) (by simp)]

theorem signed_exit (hs : |s| = 1) (ht : |t| = 1)
    (hx : x m N Z s (U v) (Y v) = s * C.D) :
    U v = C.plane m N Z s + s * m * t * (t * Y v) := by
  have he := (on_plane hs).mp hx
  rcases (abs_eq zero_le_one).mp ht with rfl | rfl <;> linarith

theorem extreme_room (hc : C.corners R m N Z) : C.room R m N Z := by
  intro s hs
  refine ⟨corners_floor hc hs, ?_⟩
  intro t ht
  obtain ⟨v, hv, _, hx, hy⟩ := hc s t hs ht
  have hv₀ := zero_lt_one.trans hv
  have hu := signed_exit hs ht hx
  have hq := sub_pos.mpr C.margin
  have he : t * C.outer t v = C.η + (C.Q - C.η) / v := by
    rcases (abs_eq zero_le_one).mp ht with rfl | rfl <;> unfold outer <;> ring
  refine ⟨t * C.outer t v, ?_, ?_, ?_, ?_⟩
  · have h₀ := div_le_self hq.le hv.le
    linarith
  · have hty : t * y m N Z s (C.fast R v) (C.outer t v) ≤ C.B := by
      apply (le_abs_self _).trans
      rw [abs_mul, ht, one_mul]
      exact hy
    unfold y at hty
    rw [hx] at hty
    unfold edge
    linarith
  · linarith [div_pos hq hv₀]
  · rw [← hu, he, fast]
    apply le_of_eq
    field_simp
    ring

theorem ray_contact (hR : C.δ < R) (hc : C.room R m N Z) (hs : |s| = 1)
    (h : C.ray R U Y) (hv : 1 ≤ v) (hx : x m N Z s (U v) (Y v) = s * C.D) :
    |y m N Z s (U v) (Y v)| ≤ C.B := by
  obtain ⟨hl, hu, hy⟩ := ray_bounds h hv
  have hp := C.growing.trans_lt hR
  have hk := (hc s hs).1
  have ht (t : ℝ) (ht : |t| = 1) : t * y m N Z s (U v) (Y v) ≤ C.B := by
    obtain ⟨z, _, he, hz⟩ := (hc s hs).2 t ht
    have hw : t * Y v ≤ C.Q := by
      apply (le_abs_self _).trans
      rw [abs_mul, ht, one_mul]
      exact hy
    have hK : R + |s * m * t| * C.Q < C.plane m N Z s := by
      rwa [signed_magnitude hs ht]
    have h₁ : t * Y v ≤ z := by
      rcases le_total (t * Y v) C.η with hn | hn
      · exact hn.trans hz.1.le
      apply branch_limit hR hK hz hw
      rw [← signed_exit hs ht hx]
      have h₂ := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hn)
      have h₃ := mul_le_mul_of_nonneg_right (shrinking_bound h hv ht)
        (add_nonneg hp.le C.growing)
      unfold fast at h₂
      linarith
    unfold edge at he
    unfold y
    rw [hx]
    linarith
  exact abs_le.mpr ⟨by linarith [ht (-1) (by simp)], by simpa using ht 1 (by simp)⟩

theorem catches (hR : C.δ < R) (hc : C.room R m N Z) : C.captures R m N Z := by
  intro s hs U Y h
  obtain ⟨v, hv, hh, hx⟩ := first_arrival hR hs (hc s hs).1
    (hc (-s) (by rwa [abs_neg])).1 h
  exact ⟨v, hv, hh, hx, ray_contact hR hc hs h hv.le hx⟩

theorem capture_iff (hR : C.δ < R) :
    C.captures R m N Z ↔ C.aperture R m N Z :=
  ⟨fun h => (room_iff hR).mpr (extreme_room (fun s _ hs ht =>
    h s hs _ _ (C.extreme_ray R ht))), fun h => catches hR ((room_iff hR).mp h)⟩

theorem corners_iff (hR : C.δ < R) :
    C.corners R m N Z ↔ C.aperture R m N Z :=
  ⟨fun hc => (room_iff hR).mpr (extreme_room hc),
    fun ha s _ hs ht => (capture_iff hR).mpr ha s hs _ _ (C.extreme_ray R ht)⟩

end Fusion.Geometry.Plate
