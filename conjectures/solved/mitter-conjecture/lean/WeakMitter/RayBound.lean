module

public import WeakMitter.LinearSymbol
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


open Set

def rayFactor (x : ℝ) : ℝ := 1 - (35 / 24) * x + (5 / 8) * x^2

def rayMajorant (a t : ℝ) : ℝ := t * rayFactor (a * t^2) / (1 - a * t^2)^3

def rayRate (a t : ℝ) : ℝ :=
  (1 + (5 / 8) * (a * t^2) * (1 - a * t^2)^2) / (1 - a * t^2)^4

lemma rayFactor_bound {a : ℝ} (ha : a ≤ 1) : 4 * a * rayFactor a ≤ 7 / 8 := by
  unfold rayFactor
  linarith [sq_nonneg (a - 1 / 2), mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (a - 1 / 2))]

lemma ray_positive {a t : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 - a * t^2 := by
  have ht' : t^2 ≤ 1 := by nlinarith [ht.1, ht.2]
  nlinarith [mul_le_mul_of_nonneg_left ht' ha]

lemma ray_derivative {a t : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (rayMajorant a) (rayRate a t) t := by
  have hn := ray_positive ha ha' ht
  have h := ((hasDerivAt_id' t).pow 2).const_mul a
  have hf := ((h.const_mul (35 / 24)).const_sub 1).add ((h.pow 2).const_mul (5 / 8))
  have hd := ((hasDerivAt_id' t).mul hf).div ((h.const_sub 1).pow 3) (pow_ne_zero _ hn.ne')
  convert hd using 1
  · rfl
  unfold rayRate
  simp only [Pi.pow_apply]
  push_cast
  norm_num
  field_simp
  ring

lemma interval_mono {f g : ℝ → ℝ} (h : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t) : f 0 ≤ f 1 := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => h t (Ioo_subset_Icc_self ht))
  have hc' := hg c (Ioo_subset_Icc_self hc)
  rw [he, sub_zero, div_one] at hc'
  exact sub_nonneg.mp hc'

theorem ray_bound {a M : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hm : 0 ≤ M) {f g : ℝ → ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (g t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, |g t| * (1 - a * t^2)^4 ≤ M) :
    |f 1 - f 0| * (1 - a)^3 ≤ M * rayFactor a := by
  have H (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |g t| ≤ M * rayRate a t := by
    unfold rayRate
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos (ray_positive ha ha' ht) _)]
    refine (hb t ht).trans ?_
    exact le_mul_of_one_le_right hm (le_add_of_nonneg_right (by positivity))
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := (ray_derivative ha ha' ht).const_mul M
  have h₁ := interval_mono (fun t ht => (hd t ht).sub (h t ht))
    (fun t ht => sub_nonneg.mpr ((le_abs_self _).trans (H t ht)))
  have h₂ := interval_mono (fun t ht => (hd t ht).add (h t ht))
    (fun t ht => by linarith [(neg_le_abs _).trans (H t ht)])
  simp only [Pi.sub_apply, Pi.add_apply, rayMajorant, zero_mul, one_pow, mul_one, one_mul,
    zero_div, mul_zero] at h₁ h₂
  rw [← le_div_iff₀ (pow_pos (sub_pos.mpr ha') _), mul_div_assoc]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end WeakMitter
