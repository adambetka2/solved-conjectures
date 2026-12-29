module

public import Frankl.SplitVariation

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

namespace Mixture

variable {D E H : Finset (Finset α)} {w v u : Finset (Finset α) → ℝ}

theorem log_mix {g h c : ℝ} (hg : 0 < g) (hh : 0 < h) (hc : 0 < c) :
    h * (log c - log h) ≤ (g + h) * (log (g + c) - log (g + h)) := by
  have hd := add_pos hg hh
  have he := add_pos hg hc
  have h₁ := log_le_sub_one_of_pos (div_pos hd he)
  have h₂ := log_le_sub_one_of_pos (div_pos (mul_pos hc hd) (mul_pos hh he))
  rw [log_div hd.ne' he.ne'] at h₁
  rw [log_div (mul_pos hc hd).ne' (mul_pos hh he).ne', log_mul hc.ne' hd.ne',
    log_mul hh.ne' he.ne'] at h₂
  have hv : g * ((g + h) / (g + c) - 1) + h * (c * (g + h) / (h * (g + c)) - 1) = 0 := by
    field_simp
    ring
  linarith [mul_le_mul_of_nonneg_left h₁ hg.le, mul_le_mul_of_nonneg_left h₂ hh.le]

theorem log_imbalance {g h : ℝ} (hh : 0 < h) (hs : h < g) :
    h ^ 2 * (log (g + h) - log h) < g ^ 2 * (log (g + h) - log g) := by
  have hg := hh.trans hs
  have hd := add_pos hg hh
  have hhg := log_lt_sub_one_of_pos (div_pos hg hh) (ne_of_gt ((one_lt_div hh).mpr hs))
  have hgd := log_le_sub_one_of_pos (div_pos hg hd)
  rw [log_div hg.ne' hh.ne'] at hhg
  rw [log_div hg.ne' hd.ne'] at hgd
  have hv : h ^ 2 * (g / h - 1) + (g ^ 2 - h ^ 2) * (g / (g + h) - 1) = 0 := by
    field_simp
    ring
  have he : 0 ≤ g ^ 2 - h ^ 2 := by nlinarith
  linarith [mul_lt_mul_of_pos_left hhg (sq_pos_of_pos hh), mul_le_mul_of_nonneg_left hgd he]

theorem log_curvature {g h c : ℝ} (hh : 0 < h) (hs : h < g) (hc : 0 < c) :
    g * h * (2 * log c - log g - log h) -
    g * (g + h) * (2 * log (g + c) - log g - log (g + h)) -
    h * (g + h) * (2 * log h - log h - log (g + h)) < 0 := by
  have hg := hh.trans hs
  have hu := mul_le_mul_of_nonneg_left (log_mix hg hh hc) hg.le
  linarith [log_imbalance hh hs]

end Mixture

end Frankl
