module

public import Fusion.Transport.LabelTaper

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Gate

open CellTest Filter Topology

variable {A ρ t : ℝ}

def pinch (A t : ℝ) : ℝ := t * (1 - t ^ 2 / A ^ 2)

def phase (A ρ t : ℝ) : ℝ := (4 / ρ) * pinch A t

def cutoff (A ρ t : ℝ) : ℝ := mask (phase A ρ t)

theorem phase_smooth (A ρ : ℝ) : ContDiff ℝ 2 (phase A ρ) :=
  contDiff_const.mul (contDiff_id.mul (contDiff_const.sub ((contDiff_id.pow 2).div_const _)))

theorem cutoff_smooth (A ρ : ℝ) : ContDiff ℝ 2 (cutoff A ρ) :=
  mask_smooth.comp (phase_smooth A ρ)

theorem cutoff_range (A ρ t : ℝ) : 0 ≤ cutoff A ρ t ∧ cutoff A ρ t ≤ 1 :=
  mask_range _

theorem pinch_size (ha : 0 < A) (ht : |t| ≤ A) :
    |t| * (A - |t|) / A ≤ |pinch A t| ∧ |pinch A t| ≤ 2 * (|t| * (A - |t|) / A) ∧
    |pinch A t| ≤ |t| := by
  have hc : 0 ≤ 1 - t ^ 2 / A ^ 2 :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (sq_le_sq.mpr (ht.trans (le_abs_self _))))
  rw [pinch, abs_mul, abs_of_nonneg hc]
  refine ⟨?_, ?_, mul_le_of_le_one_right (abs_nonneg _) (by
    linarith [show 0 ≤ t ^ 2 / A ^ 2 by positivity])⟩
  · rw [← sq_abs t]
    field_simp
    nlinarith only [mul_nonneg (sq_nonneg |t|) (sub_nonneg.mpr ht)]
  · rw [← sq_abs t]
    field_simp
    nlinarith only [mul_nonneg (abs_nonneg t) (sq_nonneg (A - |t|))]

theorem cutoff_charge (ha : 0 < A) (hρ : 0 < ρ) (ht : |t| ≤ A) :
    1 - cutoff A ρ t ≤ lowLabel ρ t + lowLabel ρ (A - |t|) := by
  have hc := (cutoff_range A ρ t).1
  have hp := (lowLabel_range ρ t).1
  have hq := (lowLabel_range ρ (A - |t|)).1
  rcases le_total |t| ρ with hl | hl
  · rw [lowLabel_full hρ hl]
    linarith
  rcases le_total (A - |t|) ρ with hr | hr
  · rw [lowLabel_full hρ (by rwa [abs_of_nonneg (sub_nonneg.mpr ht)] : |(A - |t|)| ≤ ρ)]
    linarith
  have hh : ρ/2 ≤ |t| * (A - |t|) / A := by
    rw [le_div_iff₀ ha]
    nlinarith only [mul_le_mul_of_nonneg_left hr (abs_nonneg t),
      mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr ht)]
  have he : 2 ≤ |phase A ρ t| := by
    rw [phase, abs_mul, abs_of_pos (by positivity : 0 < 4 / ρ), div_mul_eq_mul_div,
      le_div_iff₀ hρ]
    linarith [hh.trans (pinch_size ha ht).1]
  rw [cutoff, mask_one he, sub_self]
  exact add_nonneg hp hq

theorem cutoff_quiet (hρ : 0 < ρ) (ht : |pinch A t| < ρ/4) :
    cutoff A ρ =ᶠ[𝓝 t] fun _ => 0 := by
  have he : |phase A ρ t| < 1 := by
    rw [phase, abs_mul, abs_of_pos (by positivity : 0 < 4 / ρ), div_mul_eq_mul_div,
      div_lt_iff₀ hρ]
    linarith
  filter_upwards [((phase_smooth A ρ).continuous.abs.continuousAt.eventually (gt_mem_nhds he))]
    with u hu
  exact mask_zero (le_of_lt hu)

theorem cutoff_corner (ha : 0 < A) (hρ : 0 < ρ) (ht : |t| = A) :
    cutoff A ρ t = 0 := by
  apply (cutoff_quiet hρ _).eq_of_nhds
  rw [pinch, ← sq_abs t, ht, div_self (by positivity : A ^ 2 ≠ 0), sub_self, mul_zero, abs_zero]
  positivity

private theorem phase_deriv (A ρ t : ℝ) :
    deriv (phase A ρ) t = 4/ρ * (1 - 3*t^2/A^2) := by
  have hd := hasDerivAt_id' t
  have he := (hd.fun_mul (((hd.fun_pow 2).div_const (A^2)).const_sub 1)).const_mul (4/ρ)
  refine he.deriv.trans ?_
  push_cast
  ring

private theorem phase_rates (hρ : 0 < ρ) (hr : ρ ≤ A) (ht : |t| ≤ A) :
    ρ * |deriv (phase A ρ) t| ≤ 8 ∧ ρ^2 * |deriv (deriv (phase A ρ)) t| ≤ 24 := by
  have ha := hρ.trans_le hr
  have he : deriv (deriv (phase A ρ)) t = 4/ρ * (-(6*t/A^2)) := by
    rw [funext (phase_deriv A ρ)]
    have hd := (hasDerivAt_id' t).fun_pow 2
    refine ((((hd.const_mul 3).div_const (A^2)).const_sub 1).const_mul (4/ρ)).deriv.trans ?_
    push_cast
    ring
  have hp := sq_le_sq.mpr (ht.trans (le_abs_self _))
  constructor
  · rw [phase_deriv, abs_mul, abs_of_pos (by positivity : 0 < 4/ρ), ← mul_assoc,
      mul_div_cancel₀ _ hρ.ne']
    have hh : |1 - 3*t^2/A^2| ≤ 2 := by
      rw [abs_le]
      have h : 3*t^2/A^2 ≤ 3 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      constructor <;> linarith [show 0 ≤ 3*t^2/A^2 by positivity]
    linarith
  · rw [he, abs_mul, abs_of_pos (by positivity : 0 < 4/ρ), abs_neg, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos (sq_pos_of_pos ha)]
    have hh := mul_le_mul hr ht (abs_nonneg _) ha.le
    field_simp
    linarith

theorem cutoff_rates (hρ : 0 < ρ) (hr : ρ ≤ A) (ht : |t| ≤ A) :
    ρ * |deriv (cutoff A ρ) t| ≤ 32 ∧ ρ^2 * |deriv (deriv (cutoff A ρ)) t| ≤ 2016 := by
  have hp := phase_smooth A ρ
  have hm := mask_smooth
  have he (x : ℝ) : deriv (cutoff A ρ) x =
      deriv mask (phase A ρ x) * deriv (phase A ρ) x :=
    ((hm.differentiable (by decide) _).hasDerivAt.comp x
      (hp.differentiable (by decide) _).hasDerivAt).deriv
  have ha := ((deriv_smooth hm).differentiable one_ne_zero _).hasDerivAt.comp t
    (hp.differentiable (by decide) _).hasDerivAt
  have hb := ((deriv_smooth hp).differentiable one_ne_zero t).hasDerivAt
  obtain ⟨hl,hu⟩ := phase_rates hρ hr ht
  obtain ⟨hl',hu'⟩ := mask_rates (phase A ρ t)
  constructor
  · rw [he, abs_mul]
    linarith [mul_le_mul hl' hl (by positivity) (by norm_num)]
  · rw [funext he]
    have he' := (ha.fun_mul hb).deriv
    rw [show deriv (fun x => deriv mask (phase A ρ x) * deriv (phase A ρ) x) t = _
      from he']
    simp only [Function.comp_apply]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _))
    simp only [abs_mul]
    have h₁ := mul_le_mul hu' (pow_le_pow_left₀ (by positivity) hl 2) (sq_nonneg _) (by norm_num)
    have h₂ := mul_le_mul hl' hu (by positivity) (by norm_num)
    linarith only [h₁,h₂]

end Gate

end Fusion.Transport
