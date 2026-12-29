module

public import Fusion.Geometry.Area
public import Fusion.Geometry.Contact
public import Fusion.Geometry.Coincidence

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set Real

namespace Hardware

variable {D : Hardware} {S : Section} {m s N Z t : ℝ}

theorem clear_plane (hd : D.clear S) (hm : |m| ≤ S.M) (hn : |N| ≤ S.F + S.I)
    (hz : |Z| ≤ S.T) : D.C.aperture D.P.R m N Z := by
  obtain ⟨A,u,ha,hu,rfl⟩ := dipole_reach S hn
  exact (Plate.capture_iff D.outward).mp (hd ⟨m,A,Z,u,⟨hm,ha,hz⟩,hu⟩)

theorem critical_range (D : Hardware) (S : Section) : D.critical S ∈ Icc 0 S.M :=
  ⟨le_min S.nonneg (div_nonneg (add_nonneg D.depth.le (by have := S.tangent; positivity))
    (mul_nonneg (by norm_num) (add_nonneg D.C.distance.le (add_nonneg S.normal S.reach)))),
    min_le_left _ _⟩

theorem entry_of_clear (hd : D.clear S) : D.entry S := by
  obtain ⟨ht,hu⟩ := D.critical_range S
  have hh := (clear_plane hd ((abs_of_nonneg ht).le.trans hu)
    (show |-(S.F + S.I)| ≤ S.F + S.I by rw [abs_neg,abs_of_nonneg (add_nonneg S.normal S.reach)])
    (show |-S.T| ≤ S.T by rw [abs_neg,abs_of_nonneg S.tangent]) 1 (by norm_num)).1
  rw [abs_of_nonneg ht, Plate.plane, Plate.shift] at hh
  unfold entry
  linarith

theorem plane_floor (he : D.entry S) (ht : t ∈ Icc 0 S.M) :
    D.P.R + (S.F + S.I) + (D.C.Q + 2 * S.T) * t <
      D.C.D + (D.C.D + (S.F + S.I)) * t ^ 2 := by
  have hd := add_pos_of_pos_of_nonneg D.C.distance (add_nonneg S.normal S.reach)
  unfold entry critical at he
  dsimp only at he
  rcases le_total S.M ((D.C.Q + 2 * S.T) / (2 * (D.C.D + (S.F + S.I)))) with hu | hu
  · rw [min_eq_left hu] at he
    have hh := (le_div_iff₀ (by positivity)).mp hu
    have hs := sub_nonneg.mpr ht.2
    linarith only [he, mul_nonneg hd.le (sq_nonneg (S.M - t)),
      mul_le_mul_of_nonneg_left hh hs]
  rw [min_eq_right hu] at he
  field_simp at he
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4 * (D.C.D + (S.F + S.I)) by positivity)
  linarith only [he, sq_nonneg (2 * (D.C.D + (S.F + S.I)) * t - (D.C.Q + 2 * S.T))]

theorem housing (he : D.entry S) : S.F + S.I < D.C.D := by
  have hh := plane_floor he (t := 0) ⟨le_rfl, S.nonneg⟩
  linarith [D.P.span]

theorem at_start (he : D.entry S) (hm : |m| ≤ S.M) (hn : |N| ≤ S.F + S.I)
    (hz : |Z| ≤ S.T) (hs : |s| = 1) :
    D.P.R + |m| * D.C.Q < D.C.plane m N Z s := by
  have hh := plane_floor he ⟨abs_nonneg _,hm⟩
  rw [sq_abs] at hh
  have hp : 0 ≤ 1 - m ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg m) (hm.trans S.small.le) 2
    rw [sq_abs,one_pow] at h
    linarith
  have h₀ : |s * Plate.shift m N Z| ≤ (1 - m ^ 2) * (S.F + S.I) + 2 * |m| * S.T := by
    rw [abs_mul, hs, one_mul, Plate.shift]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact add_le_add (mul_le_mul_of_nonneg_left hn hp)
      (mul_le_mul_of_nonneg_left hz (by positivity))
  rw [Plate.plane]
  linarith only [hh,(abs_le.mp h₀).1]

end Hardware

namespace Plate

variable {C : Plate} {K R a : ℝ}

theorem root_data (hR : C.δ < R) (hK : R + |a| * C.Q < K) :
    0 < C.radical R K a ∧ 0 < C.start K a + √(C.radical R K a) ∧
    C.rootHeight R K a ∈ Ioo C.η C.Q ∧
    (C.rootHeight R K a - C.η) * (K + a * C.rootHeight R K a + C.δ) = C.base R := by
  let A := C.start K a
  let b := R + C.δ
  let Δ := C.radical R K a
  have hb : 0 < b := add_pos_of_pos_of_nonneg (C.growing.trans_lt hR) C.growing
  have hv := sub_pos.mpr C.margin
  have hh : b < A + a * (C.Q - C.η) := by
    have hu := mul_le_mul_of_nonneg_right (neg_le_abs a) (C.shrinking.trans C.margin.le)
    unfold b A start
    linarith
  have h₀ : (2 * b - A) ^ 2 < Δ := by
    have he : Δ = A ^ 2 + 4 * a * ((C.Q - C.η) * b) := rfl
    linarith only [he, mul_lt_mul_of_pos_left hh hb]
  have hd := (sq_nonneg _).trans_lt h₀
  have h₁ : 2 * b - A < √Δ := by
    nlinarith only [h₀,sq_sqrt hd.le,sqrt_nonneg Δ]
  have h₂ : 0 < A + √Δ := by linarith
  have hc : 0 < C.base R := mul_pos hv hb
  have hr : C.rootHeight R K a = C.η + 2 * C.base R / (A + √Δ) := rfl
  refine ⟨hd,h₂,⟨?_,?_⟩,?_⟩
  · rw [hr]
    exact lt_add_of_pos_right _ (by positivity)
  · rw [hr, ← lt_sub_iff_add_lt', div_lt_iff₀ h₂]
    change 2 * ((C.Q - C.η) * b) < _
    linarith only [mul_lt_mul_of_pos_left h₁ hv]
  rw [hr, add_sub_cancel_left, show K + a * (C.η + 2 * C.base R / (A + √Δ)) + C.δ =
    A + a * (2 * C.base R / (A + √Δ)) by unfold A start; ring]
  have he : (√Δ) ^ 2 = A ^ 2 + 4 * a * C.base R := sq_sqrt hd.le
  field_simp
  nlinarith only [he]

theorem width_of_pass {m N Z s t : ℝ} (hR : C.δ < R) (h : C.aperture R m N Z)
    (hs : |s| = 1) (ht : |t| = 1) : C.requirement R m N Z s t ≤ C.B := by
  obtain ⟨hk,he⟩ := h s hs
  rw [← signed_magnitude hs ht] at hk
  obtain ⟨_,_,hr,hd⟩ := root_data hR hk
  have hu := branch_limit hR hk (he t ht) hr.2.le hd.le
  exact add_le_of_le_sub_left (hu.trans (min_le_right _ _))

theorem pass_of_width {m N Z : ℝ} (hR : C.δ < R)
    (hk : ∀ s, |s| = 1 → R + |m| * C.Q < C.plane m N Z s)
    (hw : ∀ s t, |s| = 1 → |t| = 1 → C.requirement R m N Z s t ≤ C.B) :
    C.aperture R m N Z := by
  apply (room_iff hR).mpr
  intro s hs
  refine ⟨hk s hs, ?_⟩
  intro t ht
  have hh := hk s hs
  rw [← signed_magnitude hs ht] at hh
  obtain ⟨_,_,hr,hd⟩ := root_data hR hh
  exact ⟨_, hr.2.le, le_sub_left_of_add_le (hw s t hs ht), hr.1, hd.ge⟩

end Plate

end Fusion.Geometry
