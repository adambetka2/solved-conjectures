module

public import Fusion.Geometry.Phase

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Real Set

theorem half_signal (k m A Z A' Z' x y u : ℝ) :
    ((Magnet.mk k m A Z u).U x y - (Magnet.mk k m A' Z' u).U x y) / 2 =
      mismatch k m ((A - A') / 2) ((Z - Z') / 2)
        (spanPhase m x y + (phase m A Z + phase m A' Z') / 2) := by
  let a := 2 * k * (spanPhase m x y + phase m A Z)
  let b := 2 * k * (spanPhase m x y + phase m A' Z')
  have hp : (a - b) / 2 = 2 * k * phase m ((A - A') / 2) ((Z - Z') / 2) := by
    unfold a b phase
    ring
  have hq : (a + b) / 2 =
      2 * k * (spanPhase m x y + (phase m A Z + phase m A' Z') / 2) := by unfold a b; ring
  have hs := sin_sub_sin a b
  rw [hp,hq] at hs
  unfold a b phase at hs
  simp only [Magnet.U, normalField, bow, mismatch, wave, phase]
  linear_combination gain m / (4 * (2 * k)) * hs

theorem opposite_signal (k m A Z x y u : ℝ) :
    ((Magnet.mk k m A Z u).U x y - (Magnet.mk k m (-A) (-Z) u).U x y) / 2 =
      mismatch k m A Z (spanPhase m x y) := by
  rw [half_signal,show (A - -A) / 2 = A by ring, show (Z - -Z) / 2 = Z by ring,
    show (phase m A Z + phase m (-A) (-Z)) / 2 = 0 by unfold phase; ring,add_zero]

theorem signal_interval {k m A Z e N v r : ℝ} (hv : |v| ≤ |r|) (hk : 0 < k)
    (hr : 2 * k * |r| ≤ 1 / 2) (h₀ : |mismatch k m A Z 0 - e| ≤ N)
    (h₁ : |mismatch k m A Z r - e| ≤ N) : |mismatch k m A Z v - e| ≤ N := by
  have hlo : cos (2 * k * r) ≤ cos (2 * k * v) := by
    rw [← cos_abs (2 * k * r), ← cos_abs (2 * k * v), abs_mul (2*k) r, abs_mul (2*k) v,
      abs_of_pos (by positivity : 0 < 2 * k)]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [two_le_pi])
      (mul_le_mul_of_nonneg_left hv (by positivity))
  have hhi := cos_le_one (2 * k * v)
  simp only [mismatch, mul_zero, cos_zero, abs_le] at h₀ h₁ ⊢
  let c := gain m * wave k (phase m A Z)
  rcases le_total 0 c with hc|hc
  · have hl := mul_le_mul_of_nonneg_left hlo hc
    have hu := mul_le_mul_of_nonneg_left hhi hc
    unfold c at hl hu
    constructor <;> linarith only [h₀,h₁,hl,hu]
  · have hl := mul_le_mul_of_nonpos_left hlo hc
    have hu := mul_le_mul_of_nonpos_left hhi hc
    unfold c at hl hu
    constructor <;> linarith only [h₀,h₁,hl,hu]

namespace Section

variable {S : Section} {J : Access} {k A Z A' Z' : ℝ} {p : Scan}

theorem collision_bias :
    S.collision J k A Z ↔ ∃ e, |e| ≤ J.C ∧ |mismatch k S.M A Z 0 - e| ≤ J.N ∧
      |mismatch k S.M A Z (S.span J) - e| ≤ J.N := by
  simp only [collision,Access.total,abs_le]
  constructor
  · rintro ⟨h₀,h₁,h₂⟩
    refine ⟨max (-J.C) (max (mismatch k S.M A Z 0 - J.N)
      (mismatch k S.M A Z (S.span J) - J.N)), ?_⟩
    have hc := J.shared
    have hn := J.localNoise
    refine ⟨⟨le_max_left _ _,max_le (by linarith) (max_le (by linarith) (by linarith))⟩, ?_⟩
    have hm := le_max_right (-J.C) (max (mismatch k S.M A Z 0 - J.N)
      (mismatch k S.M A Z (S.span J) - J.N))
    have ha := (le_max_left _ _).trans hm
    have hb := (le_max_right _ _).trans hm
    refine ⟨⟨?_,by linarith only [ha]⟩,⟨?_,by linarith only [hb]⟩⟩ <;>
      rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le] <;>
      exact max_le (by linarith) (max_le (by linarith) (by linarith))
  · rintro ⟨e,he,h₀,h₁⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem scan_difference (h : S.records J k p A Z) (h' : S.records J k p A' Z') :
    ∃ e, |e| ≤ J.C ∧ ∀ x y, |x| ≤ J.J → |y| ≤ J.H →
      |((Magnet.mk k S.M A Z 0).U x y - (Magnet.mk k S.M A' Z' 0).U x y) / 2 - e| ≤ J.N := by
  obtain ⟨b,hb,h⟩ := h
  obtain ⟨b',hb',h'⟩ := h'
  refine ⟨(b' - b) / 2,abs_le.mpr ⟨by linarith [abs_le.mp hb,abs_le.mp hb'],
    by linarith [abs_le.mp hb,abs_le.mp hb']⟩,?_⟩
  intro x y hx hy
  have hr := abs_le.mp (h x y 0 hx hy (by simpa using S.reach))
  have hr' := abs_le.mp (h' x y 0 hx hy (by simpa using S.reach))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem opposite_records (hc : S.calibrated J k) :
    S.collision J k A Z ↔ ∃ p, S.records J k p A Z ∧ S.records J k p (-A) (-Z) := by
  rw [collision_bias]
  constructor
  · rintro ⟨e,he,h₀,h₁⟩
    let q (x y u : ℝ) := ((Magnet.mk k S.M A Z u).U x y +
      (Magnet.mk k S.M (-A) (-Z) u).U x y) / 2
    have hb (x y u : ℝ) (hx : |x| ≤ J.J) (hy : |y| ≤ J.H) :
        |((Magnet.mk k S.M A Z u).U x y - (Magnet.mk k S.M (-A) (-Z) u).U x y) / 2 - e| ≤ J.N := by
      rw [opposite_signal]
      apply signal_interval _ hc.1 _ h₀ h₁
      · rw [abs_of_nonneg (S.span_nonneg J)]
        exact S.span_bound hx hy
      · rw [abs_of_nonneg (S.span_nonneg J)]
        exact span_small hc
    refine ⟨q,⟨-e,by rwa [abs_neg],?_⟩,⟨e,he,?_⟩⟩ <;>
      intro x y u hx hy _ <;> unfold q <;> have h := abs_le.mp (hb x y u hx hy) <;>
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rintro ⟨p,h,h'⟩
    obtain ⟨e,he,hd⟩ := scan_difference h h'
    have h₀ := hd 0 0 (by simpa using J.width) (by simpa using J.height)
    have h₁ := hd J.J J.H (abs_of_nonneg J.width).le (abs_of_nonneg J.height).le
    rw [opposite_signal,show spanPhase S.M 0 0 = 0 by simp [spanPhase]] at h₀
    rw [opposite_signal] at h₁
    exact ⟨e,he,h₀,h₁⟩

end Section

end Fusion.Geometry
