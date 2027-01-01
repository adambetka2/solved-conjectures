module

public import Fusion.Transport.SmoothLength

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open Gate Filter Topology

variable {R Q ρ k θ x y t : ℝ}

def alongWeight (k θ x y t : ℝ) : ℝ :=
  smoothWeight k θ (x*exp t) (y*exp (-t))

def accumulated (k θ x y t : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..t, alongWeight k θ x y u

theorem along_continuous (k θ x y : ℝ) : Continuous (alongWeight k θ x y) :=
  (weight_smooth contDiff_const contDiff_const (contDiff_const.mul contDiff_id.exp)
    (contDiff_const.mul contDiff_id.neg.exp)).continuous

theorem accumulated_deriv (k θ x y t : ℝ) :
    deriv (accumulated k θ x y) t = alongWeight k θ x y t := by
  have hc := along_continuous k θ x y
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).deriv

theorem accumulated_symm (k θ x y t : ℝ) :
    accumulated k θ y x (-t) = -accumulated k θ x y t := by
  have he : alongWeight k θ y x = fun u => alongWeight k θ x y (-u) := by
    funext u
    rw [alongWeight,alongWeight,neg_neg,weight_symm]
  rw [accumulated,he,intervalIntegral.integral_comp_neg,neg_neg,neg_zero,intervalIntegral.integral_symm]
  rfl

theorem flow_label (x y t : ℝ) : x*exp t*(y*exp (-t)) = x*y := by
  rw [mul_mul_mul_comm,← exp_add,add_neg_cancel,exp_zero,mul_one]

theorem flow_shift (k θ x y t u : ℝ) :
    smoothWeight k θ (x*exp t*exp (-u)) (y*exp (-t)*exp u) = alongWeight k θ x y (t-u) := by
  rw [alongWeight,mul_assoc,mul_assoc,← exp_add,← exp_add,sub_eq_add_neg,neg_add,neg_neg]

theorem length_shift (hr : 0 < R) (hρ : 0 < ρ) (hy : y ≠ 0) (ht : ρ ≤ 4*R*|y|)
    (k θ Q x : ℝ) :
    (fun t => length k θ R Q ρ (x*exp t) (y*exp (-t))) =ᶠ[𝓝 0]
      fun t => length k θ R Q ρ x y + accumulated k θ x y t := by
  have hg := logBand_near hr hρ ht
  have hy' : Tendsto (fun t => y*exp (-t)) (𝓝 0) (𝓝 y) := by
    simpa only [neg_zero,exp_zero,mul_one] using (flow_right y 0).continuousAt.tendsto
  have he : length k θ R Q ρ x y =
      ∫ u in -(log Q-log y)..(0:ℝ), alongWeight k θ x y u := by
    rw [length,hg.eq_of_nhds]
    simpa only [neg_zero,neg_neg,alongWeight] using (intervalIntegral.integral_comp_neg
      (a := 0) (b := log Q-log y) (alongWeight k θ x y))
  have hc := along_continuous k θ x y
  filter_upwards [hg.comp_tendsto hy'] with t ht'
  change logBand R ρ (y*exp (-t)) = log (y*exp (-t)) at ht'
  rw [he,length,ht',log_mul hy (exp_pos _).ne',log_exp,accumulated,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  simp_rw [flow_shift]
  rw [intervalIntegral.integral_comp_sub_left,sub_zero,
    show t-(log Q-(log y + -t)) = -(log Q-log y) by ring]

theorem reverse_shift (hq : 0 < Q) (hρ : 0 < ρ) (hx : x ≠ 0) (ht : ρ ≤ 4*|x| *Q)
    (k θ R y : ℝ) :
    (fun t => length k θ Q R ρ (y*exp (-t)) (x*exp t)) =ᶠ[𝓝 0]
      fun t => length k θ Q R ρ y x - accumulated k θ x y t := by
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg (G := ℝ)).continuousAt (x := 0) |>.tendsto
  have he := length_shift hq hρ hx (by linarith : ρ ≤ 4*Q*|x|) k θ R y
  simpa only [Function.comp_def,neg_neg,accumulated_symm k θ x y,sub_eq_add_neg] using
    he.comp_tendsto hn

end Island

end Fusion.Transport
