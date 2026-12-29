module

public import Fusion.Transport.MarkedOperator

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open Gate CellTest

variable {α β δ R t σ : ℝ} {f g : ℝ → ℝ}

def window (α β δ t : ℝ) : ℝ := step ((t-α)/δ)*step ((β-t)/δ)

def labelWindow (R σ α β δ t : ℝ) : ℝ := window α β δ (σ*t/R)

theorem window_smooth (α β δ : ℝ) : ContDiff ℝ 2 (window α β δ) :=
  (step_smooth.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (step_smooth.comp ((contDiff_const.sub contDiff_id).div_const _))

theorem window_range (α β δ t : ℝ) : 0 ≤ window α β δ t ∧ window α β δ t ≤ 1 :=
  ⟨mul_nonneg (step_range _).1 (step_range _).1,
    (mul_le_of_le_one_left (step_range _).1 (step_range _).2).trans (step_range _).2⟩

theorem window_full (hδ : 0 < δ) (hl : α+δ ≤ t) (hu : t ≤ β-δ) :
    window α β δ t = 1 := by
  rw [window,step_one ((le_div_iff₀ hδ).mpr (by linarith : 1*δ ≤ t-α)),
    step_one ((le_div_iff₀ hδ).mpr (by linarith : 1*δ ≤ β-t)),one_mul]

theorem window_out (hδ : 0 < δ) (ht : ¬(α < t ∧ t < β)) : window α β δ t = 0 := by
  unfold window
  rcases le_or_gt t α with h | h
  · rw [step_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hδ.le),zero_mul]
  · have hu := not_lt.mp (fun h' => ht ⟨h,h'⟩)
    rw [step_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hδ.le),mul_zero]

theorem label_smooth (R σ α β δ : ℝ) : ContDiff ℝ 2 (labelWindow R σ α β δ) :=
  (window_smooth α β δ).comp ((contDiff_const.mul contDiff_id).div_const _)

private theorem side_rates {d l : ℝ} (hd : ∀ t, HasDerivAt f d t) (he : |d| = l) (t : ℝ) :
    |deriv (fun s => step (f s)) t| ≤ 2*l ∧
    |deriv (deriv (fun s => step (f s))) t| ≤ 15*l^2 := by
  have hh := composition_rates step_smooth (d := fun _ => d) hd (hasDerivAt_const t d)
  rw [hh.1,hh.2,mul_zero,add_zero,abs_mul,abs_mul,abs_pow,he]
  exact ⟨mul_le_mul_of_nonneg_right (step_rates _).1 (he ▸ abs_nonneg _),
    mul_le_mul_of_nonneg_right (step_rates _).2 (sq_nonneg _)⟩

private theorem pair_rates {L : ℝ} (hL : 0 ≤ L)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hp : |f t| ≤ 1) (hq : |g t| ≤ 1)
    (hu : |deriv f t| ≤ 2*L ∧ |deriv (deriv f) t| ≤ 15*L^2)
    (hv : |deriv g t| ≤ 2*L ∧ |deriv (deriv g) t| ≤ 15*L^2) :
    |deriv (fun s => f s*g s) t| ≤ 4*L ∧
    |deriv (deriv (fun s => f s*g s)) t| ≤ 38*L^2 := by
  obtain ⟨h₁,h₂⟩ := product_rates hf hg t
  rw [h₁,h₂]
  have ha (a : ℝ) : |a*g t| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hq
  have hb (a : ℝ) : |f t*a| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hp
  constructor
  · refine (abs_add_le _ _).trans ((add_le_add ((ha _).trans hu.1) ((hb _).trans hv.1)).trans ?_)
    exact le_of_eq (by ring)
  · have hm : |2*deriv f t*deriv g t| ≤ 2*(2*L)*(2*L) := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hu.1 (by norm_num)) hv.1 (abs_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add ((ha _).trans hu.2) hm)) ((hb _).trans hv.2)).trans ?_)
    exact le_of_eq (by ring)

theorem label_rates (hr : 0 < R) (hs : σ = 1 ∨ σ = -1) (hδ : 0 < δ) (α β t : ℝ) :
    |deriv (labelWindow R σ α β δ) t| ≤ 4*(1/(R*δ)) ∧
    |deriv (deriv (labelWindow R σ α β δ)) t| ≤ 38*(1/(R*δ))^2 := by
  let f (z : ℝ) := (σ*z/R-α)/δ
  let g (z : ℝ) := (β-σ*z/R)/δ
  have hx (z : ℝ) := ((hasDerivAt_id' z).const_mul σ).div_const R
  have hd (z : ℝ) : HasDerivAt f (σ/(R*δ)) z := by
    convert ((hx z).sub_const α).div_const δ using 1
    ring
  have he (z : ℝ) : HasDerivAt g (-(σ/(R*δ))) z := by
    convert ((hx z).const_sub β).div_const δ using 1
    ring
  have hn : |σ/(R*δ)| = 1/(R*δ) := by
    rw [abs_div,abs_of_pos (mul_pos hr hδ)]
    rcases hs with rfl | rfl <;> norm_num
  have hf : ContDiff ℝ 2 (fun z => step (f z)) := step_smooth.comp (show ContDiff ℝ 2 f by
    unfold f; fun_prop)
  have hg : ContDiff ℝ 2 (fun z => step (g z)) := step_smooth.comp (show ContDiff ℝ 2 g by
    unfold g; fun_prop)
  have hb (x : ℝ) : |step x| ≤ 1 := by rw [abs_of_nonneg (step_range x).1]; exact (step_range x).2
  exact pair_rates (by positivity) hf hg (hb _) (hb _) (side_rates hd hn t)
    (side_rates he (by rw [abs_neg,hn]) t)

end Island

end Fusion.Transport
