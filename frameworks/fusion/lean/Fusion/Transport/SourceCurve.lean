module

public import Fusion.Transport.SourceSlope
public import Mathlib.Analysis.Calculus.Taylor

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

variable {S : Cell} {k : ℝ}

theorem sample_rates (hk : 0 < k) (hm : 0 < S.m) (hu : S.m ≤ 1) (x : ℝ) :
    -2 ≤ deriv (deriv (sampleLabel S k)) x ∧ deriv (deriv (sampleLabel S k)) x ≤ -2*S.m := by
  rw [(sample_second S hk x).deriv]
  let z := 2*k*(x+S.sourceY x)
  have hl := mul_le_mul_of_nonneg_left (neg_one_le_cos z) (sq_nonneg (1-S.m))
  have hr := mul_le_mul_of_nonneg_left (cos_le_one z) (sq_nonneg (1-S.m))
  dsimp [z] at hl hr
  constructor
  · nlinarith
  · linarith

theorem label_quadratic (hk : 0 < k) (hm : 0 < S.m) (hu : S.m ≤ 1) (x y : ℝ) :
    deriv (sampleLabel S k) x*(y-x)-(y-x)^2 ≤ sampleLabel S k y-sampleLabel S k x ∧
    sampleLabel S k y-sampleLabel S k x ≤ deriv (sampleLabel S k) x*(y-x)-S.m*(y-x)^2 := by
  by_cases he : x = y
  · simp [he]
  have hc : ContDiff ℝ 2 (sampleLabel S k) := by
    rw [show sampleLabel S k = _ from funext (sample_product S k)]
    unfold Cell.sourceY
    fun_prop
  obtain ⟨z,_,hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) he
    (by norm_num; exact hc.contDiffOn : ContDiffOn ℝ ((1:ℕ)+1) (sampleLabel S k) (Set.uIcc x y))
  have hf : ContDiffAt ℝ (↑(1:ℕ)) (sampleLabel S k) x :=
    (hc.of_le (by norm_num)).contDiffAt
  rw [taylorWithinEval_succ,taylor_within_zero_eval,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc he) hf Set.left_mem_uIcc,
    iteratedDeriv_succ (n := 1),iteratedDeriv_one] at hz
  norm_num [smul_eq_mul,Nat.factorial] at hz
  obtain ⟨hl,hr⟩ := sample_rates hk hm hu z
  constructor
  · linarith only [hz,mul_le_mul_of_nonneg_right hl (sq_nonneg (y-x))]
  · linarith only [hz,mul_le_mul_of_nonneg_right hr (sq_nonneg (y-x))]

end Island

end Fusion.Transport
