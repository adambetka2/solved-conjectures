module

public import Fusion.Transport.ResistanceWeight

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Gate

variable {S : Cell} {ρ θ t p D L B z : ℝ}

theorem stretch_first (hp : 0 < p) (hρ : 0 < ρ) (hr : ρ ≤ 8 * p * L)
    (hz : p * |z| ≤ D * B) : ρ * |z| ≤ 8 * D * L * B := by
  have he := mul_le_mul_of_nonneg_right hr (abs_nonneg z)
  have hl : 0 < L := pos_of_mul_pos_right (hρ.trans_le hr) (by positivity)
  have hf := mul_le_mul_of_nonneg_right hz hl.le
  linarith only [he,hf]

theorem stretch_second (hp : 0 < p) (hρ : 0 < ρ) (hq : ρ ≤ 4 * p) (hr : ρ ≤ 8 * p * L)
    (hz : p^2 * |z| ≤ D * B) : ρ^2 * |z| ≤ 32 * D * L * B := by
  have he := mul_le_mul_of_nonneg_right (mul_le_mul hq hr hρ.le (by positivity)) (abs_nonneg z)
  have hl : 0 < L := pos_of_mul_pos_right (hρ.trans_le hr) (by positivity)
  have hf := mul_le_mul_of_nonneg_right hz hl.le
  linarith only [he,hf]

private theorem ratio_first {a b d c : ℝ} (hρ : 0 < ρ) (hD : 0 ≤ D) (hL : 0 < L)
    (ha : |a| * L ≤ 1) (hb : ρ * |b| ≤ 8 * D * L) (hc : ρ * |c| ≤ 32)
    (hd : d * L + a * b = c) : ρ * |d| * L ≤ firstWeight D := by
  have he := mul_le_mul_of_nonneg_left (abs_sub c (a*b)) hρ.le
  rw [← eq_sub_of_add_eq hd, abs_mul, abs_mul, abs_of_pos hL] at he
  unfold firstWeight
  linarith only [he,hc,mul_le_mul_of_nonneg_left hb (abs_nonneg a),
    mul_le_mul_of_nonneg_left ha hD]

private theorem ratio_second {a b d c u v : ℝ} (hρ : 0 < ρ) (hD : 0 ≤ D) (hL : 0 < L)
    (ha : |a| * L ≤ 1) (hb : ρ^2 * |b| ≤ 32 * D * L) (hc : ρ^2 * |c| ≤ 2016)
    (hu : ρ * |u| * L ≤ firstWeight D) (hv : ρ * |v| ≤ 8 * D * L)
    (hd : d * L + 2 * u * v + a * b = c) : ρ^2 * |d| * L ≤ secondWeight D := by
  have he := abs_sub (c - a*b) (2*u*v)
  have hf := he.trans (add_le_add_left (abs_sub c (a*b)) _)
  rw [← eq_sub_of_add_eq hd, add_sub_cancel_right, abs_mul, abs_mul, abs_mul,
    abs_mul, abs_of_pos hL, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hf
  unfold secondWeight
  linarith only [mul_le_mul_of_nonneg_left hf (sq_nonneg ρ),hc,
    mul_le_mul_of_nonneg_left hb (abs_nonneg a),
    mul_le_mul_of_nonneg_left ha hD, mul_le_mul_of_nonneg_left hu hD,
    mul_le_mul_of_nonneg_left hv (show 0 ≤ ρ * |u| by positivity)]

theorem weight_rates (S : Cell) (hθ : 0 ≤ θ) (hρ : 0 < ρ) (hρ' : ρ ≤ S.R*S.Q)
    (ht : |t| ≤ S.R*S.Q) (hc : ρ/4 ≤ |pinch (S.R*S.Q) t|) :
    let w := weight S θ ρ
    let l := resistance θ S.R S.Q t
    |w t| * l ≤ 1 ∧ ρ * |deriv w t| * l ≤ firstWeight (S.factor θ) ∧
      ρ^2 * |deriv (deriv w) t| * l ≤ secondWeight (S.factor θ) := by
  intro w l
  obtain ⟨hp, hl, hq, hr⟩ := active S hθ hρ ht hc
  have hL : 0 < l := resistance_pos hθ hp hl
  have hD := zero_le_one.trans (S.factor_one hθ)
  obtain ⟨h,h₁,h₂⟩ := weight_identity S hθ hρ hp hl
  obtain ⟨ha,hb⟩ := span_rates S hθ (abs_pos.mp hp) ht
  obtain ⟨hu,hv⟩ := cutoff_rates hρ hρ' ht
  have he := cutoff_range (S.R*S.Q) ρ t
  have hx : |w t| * l ≤ 1 := by
    rw [← abs_of_pos hL, ← abs_mul, h, abs_of_nonneg he.1]
    exact he.2
  have hx₁ := stretch_first (B := 1) hp hρ hr (ha.trans_eq (mul_one _).symm)
  have hx₂ := stretch_second (B := 1) hp hρ hq hr (hb.trans_eq (mul_one _).symm)
  rw [mul_one] at hx₁ hx₂
  have hf := ratio_first hρ hD hL hx hx₁ hu h₁
  exact ⟨hx,hf,ratio_second hρ hD hL hx hx₂ hv hf hx₁ h₂⟩

end Gate

end Fusion.Transport
