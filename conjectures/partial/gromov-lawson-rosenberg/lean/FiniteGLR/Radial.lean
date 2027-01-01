module

public import FiniteGLR.Angular

@[expose] public section

set_option autoImplicit false
noncomputable section

open Real MeasureTheory

namespace FiniteGLR.Collar

variable {k L : ℝ} {b : Bool}

theorem least_cost (hk : 0 ≤ k) (hL : 0 < L) (x : ℝ) (b : Bool) :
    IsLeast (values k L 0 x b) (cost k L b * x ^ 2) := by
  obtain ⟨hd,hf⟩ := sharp_costs k L 0 x hk hL
  cases b
  · simpa [cost] using hf
  · simpa [cost] using hd

theorem scalar_lower (hk : 0 ≤ k) (hL : 0 < L) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (huL : b → u L = 0) : cost k L b * (u 0) ^ 2 ≤ energy k L u := by
  exact (least_cost hk hL (u 0) b).2 ⟨u,hu,rfl,huL,by ring⟩

theorem comp_deriv (F : ℂ →L[ℝ] ℝ) {u : ℝ → ℂ} (hu : ContDiff ℝ 1 u) (t : ℝ) :
    deriv (fun s => F (u s)) t = F (deriv u t) := by
  have h := (hasDerivAt_const t F).clm_apply ((hu.differentiable one_ne_zero t).hasDerivAt)
  simpa using h.deriv

def density (p : ℝ) (u : ℝ → ℂ) (t : ℝ) := ‖deriv u t‖ ^ 2 + p ^ 2 * ‖u t‖ ^ 2

theorem density_continuous (p : ℝ) {u : ℝ → ℂ} (hu : ContDiff ℝ 1 u) :
    Continuous (density p u) :=
  ((hu.continuous_deriv le_rfl).norm.pow 2).add (continuous_const.mul (hu.continuous.norm.pow 2))

theorem density_nonneg (p : ℝ) (u : ℝ → ℂ) (t : ℝ) : 0 ≤ density p u t :=
  add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem real_components (k L : ℝ) {u : ℝ → ℂ} (hu : ContDiff ℝ 1 u) :
    4 * (∫ t in (0 : ℝ)..L, density k u t) =
      energy k L (fun t => Complex.reCLM (u t)) + energy k L (fun t => Complex.imCLM (u t)) := by
  have hint (F : ℂ →L[ℝ] ℝ) : IntervalIntegrable (fun t =>
      deriv (fun s => F (u s)) t ^ 2 + k ^ 2 * F (u t) ^ 2) volume 0 L := by
    have hc : ContDiff ℝ 1 (fun s => F (u s)) := F.contDiff.comp hu
    exact (((hc.continuous_deriv le_rfl).pow 2).add
      (continuous_const.mul (hc.continuous.pow 2))).intervalIntegrable _ _
  rw [energy, energy, ← mul_add, ← intervalIntegral.integral_add (hint _) (hint _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [density, comp_deriv _ hu, comp_deriv _ hu, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.reCLM_apply, Complex.imCLM_apply]
  ring

theorem radial_lower (hk : 0 ≤ k) (hL : 0 < L) {p : ℝ} {u : ℝ → ℂ}
    (hu : ContDiff ℝ 1 u) (hb : b → u L = 0) (h : k ≤ |p| ∨ u 0 = 0) :
    cost k L b * ‖u 0‖ ^ 2 ≤ 4 * ∫ t in (0 : ℝ)..L, density p u t := by
  rcases h with hp | h₀
  · have hlo (F : ℂ →L[ℝ] ℝ) :
        cost k L b * F (u 0) ^ 2 ≤ energy k L (fun t => F (u t)) :=
      scalar_lower hk hL (F.contDiff.comp hu) (by intro h; rw [Function.comp_apply, hb h, map_zero])
    calc
      _ ≤ 4 * ∫ t in (0 : ℝ)..L, density k u t := by
        rw [real_components k L hu, Complex.sq_norm, Complex.normSq_apply,
          ← pow_two, ← pow_two, mul_add]
        exact add_le_add (hlo Complex.reCLM) (hlo Complex.imCLM)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine intervalIntegral.integral_mono_on hL.le
          ((density_continuous _ hu).intervalIntegrable _ _)
          ((density_continuous _ hu).intervalIntegrable _ _) ?_
        intro t _
        have hh := pow_le_pow_left₀ hk hp 2
        rw [sq_abs] at hh
        exact add_le_add_right (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) _
  · rw [h₀, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    exact mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg hL.le (fun t _ => density_nonneg _ _ t))

end FiniteGLR.Collar
end
