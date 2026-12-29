module

public import Fusion.Geometry.Phase
public import Fusion.Geometry.Leg

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Real Set

theorem trim_range {i : ℝ} (hi : 0 ≤ i) (v : ℝ) : |trim i v| ≤ i :=
  abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hi) (min_le_left _ _)⟩

theorem trim_margin {i v d E : ℝ} (hi : 0 ≤ i) (hd : |d| ≤ i + E)
    (hv : |d - v| ≤ E) : |d - trim i v| ≤ E := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hd
  obtain ⟨h₃,h₄⟩ := abs_le.mp hv
  unfold trim
  rcases le_total i v with h|h
  · rw [min_eq_left h,max_eq_right (neg_le_self hi)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [min_eq_right h]
  rcases le_total (-i) v with h'|h'
  · rwa [max_eq_right h']
  rw [max_eq_left h']
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem phase_arcsin {x : ℝ} (hx : |x| ≤ 1 / 2) : |arcsin x| ≤ 1 := by
  have h (z : ℝ) (hz : |z| ≤ 1 / 2) : arcsin z ≤ 1 := by
    have hh := abs_le.mp hz
    rw [arcsin_le_iff_le_sin ⟨by linarith,by linarith⟩
      ⟨by linarith [two_le_pi], by linarith [two_le_pi]⟩]
    linarith [sin_ge_sub_cube (x := 1) zero_le_one]
  have hn := h (-x) (by rwa [abs_neg])
  rw [arcsin_neg] at hn
  exact abs_le.mpr ⟨by linarith,h x hx⟩

theorem phase_inverse {x y : ℝ} (hx : |x| ≤ 1 / 2) (hy : |y| ≤ 1) :
    |arcsin x - y| ≤ 2 * |x - sin y| := by
  have hf : ∀ t ∈ interior (Icc (-1:ℝ) 1), 1 / 2 ≤ deriv sin t := by
    intro t ht
    rw [(hasDerivAt_sin t).deriv]
    have hu : t ∈ Icc (-1:ℝ) 1 := interior_subset ht
    nlinarith [hu.1,hu.2,one_sub_sq_div_two_le_cos (x := t)]
  have he := (convex_Icc (-1:ℝ) 1).mul_sub_le_image_sub_of_le_deriv
    continuous_sin.continuousOn differentiable_sin.differentiableOn hf
  have hx' := abs_le.mp (phase_arcsin hx)
  have hy' := abs_le.mp hy
  have hs : sin (arcsin x) = x :=
    sin_arcsin (by linarith [abs_le.mp hx]) (by linarith [abs_le.mp hx])
  rcases le_total y (arcsin x) with h|h
  · have hb := he y hy' _ hx' h
    rw [hs] at hb
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [le_abs_self (x - sin y)]
  · have hb := he _ hx' y hy' h
    rw [hs] at hb
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [neg_le_abs (x - sin y)]

theorem recover_phase {k t v : ℝ} (hk : 0 < k) (ht : 2 * k * |t| ≤ 1 / 2) :
    |inverseWave k v - t| ≤ 2 * |v - wave k t| := by
  have hp : 0 < 2 * k := by positivity
  have hh : |2 * k * t| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos hp]; exact ht
  have hs := (abs_sin_le_abs (x := 2 * k * t)).trans hh
  have hm := trim_margin (by norm_num : (0:ℝ) ≤ 1 / 2)
    (hs.trans (le_add_of_nonneg_right (abs_nonneg (sin (2*k*t) - 2*k*v)))) le_rfl
  rw [abs_sub_comm, abs_sub_comm (sin _)] at hm
  have hi := phase_inverse (trim_range (by norm_num : (0:ℝ) ≤ 1 / 2) (2*k*v))
    (hh.trans (by norm_num))
  change |arcsin (trim (1/2) (2*k*v)) / (2*k) - t| ≤ 2 * |v - wave k t|
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  apply hi.trans
  rw [mul_assoc 2 |v - wave k t|, wave, sub_div' hp.ne', abs_div, abs_of_pos hp, div_mul_cancel₀ _ hp.ne']
  simpa only [mul_comm v (2*k)] using mul_le_mul_of_nonneg_left hm zero_le_two

end Fusion.Geometry
