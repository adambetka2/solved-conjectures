module

public import Fusion.Transport.IslandMetric

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

variable {R Q θ k x y t : ℝ}

theorem log_distance (hy : |y| ≤ Q) (hy' : y ≠ 0) : 0 ≤ log Q - log y := by
  simpa only [log_abs, sub_nonneg] using log_le_log (abs_pos.mpr hy') hy

theorem orbit_inside (hq : 0 < Q) (hx : |x| ≤ R) (hy' : y ≠ 0)
    (ht : t ∈ Set.Icc 0 (log Q - log y)) : |x * exp (-t)| ≤ R ∧ |y * exp t| ≤ Q := by
  rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
  refine ⟨(mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr ht.1))).trans hx,?_⟩
  have he := exp_le_exp.mpr ht.2
  rw [exp_sub, exp_log hq, exp_log_eq_abs hy'] at he
  rw [mul_comm]
  exact (le_div_iff₀ (abs_pos.mpr hy')).mp he

theorem straight_integral (hQ : 0 < Q) (hy' : y ≠ 0) (θ x : ℝ) :
    (∫ t in (0:ℝ)..(log Q - log y), 1 + θ*((x*exp (-t))^2 + (y*exp t)^2)) =
      crossing θ Q x y := by
  let f := fun t : ℝ => t + θ/2*((y*exp t)^2 - (x*exp (-t))^2)
  have he (t : ℝ) : HasDerivAt f (1+θ*((x*exp (-t))^2 + (y*exp t)^2)) t := by
    have hu := ((hasDerivAt_exp t).const_mul y).pow 2
    have hv := (((hasDerivAt_id' t).neg.exp).const_mul x).pow 2
    convert (hasDerivAt_id' t).add ((hu.sub hv).const_mul (θ/2)) using 1
    simp only [Pi.neg_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he t)
    ((by fun_prop : Continuous (fun t : ℝ => 1 + θ*((x*exp (-t))^2 + (y*exp t)^2))).intervalIntegrable _ _)]
  dsimp only [f, crossing]
  rw [neg_zero,exp_zero,exp_neg,exp_sub,exp_log hQ,exp_log_eq_abs hy',inv_div,
    mul_pow,mul_pow,div_pow,div_pow,sq_abs]
  field_simp
  ring

theorem curved_crossing (hq : 0 < Q) (hk : 0 ≤ k)
    (hc : k*(R+Q) ≤ 1/2) (hθ : 0 ≤ θ) (hx : |x| ≤ R) (hy : |y| ≤ Q) (hy' : y ≠ 0) :
    √(1-curvature k R Q)*crossing θ Q x y ≤ curvedCrossing k θ Q x y ∧
    curvedCrossing k θ Q x y ≤ crossing θ Q x y / √(1-curvature k R Q) := by
  have hd := log_distance hy hy'
  have hu : ContinuousOn (fun t => lineWeight k θ (x*exp (-t)) (y*exp t))
      (Set.uIcc (0:ℝ) (log Q - log y)) := by
    rw [Set.uIcc_of_le hd]
    exact weight_cont hk hc (by fun_prop) (by fun_prop) (fun _ ht => orbit_inside hq hx hy' ht) _
  have hv : Continuous (fun t : ℝ => 1 + θ*((x*exp (-t))^2 + (y*exp t)^2)) := by fun_prop
  have hl (t) (ht : t ∈ Set.Icc 0 (log Q - log y)) :=
    line_range hk hc hθ (orbit_inside hq hx hy' ht).1 (orbit_inside hq hx hy' ht).2
  rw [curvedCrossing, ← straight_integral hq hy' θ x,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
  exact ⟨intervalIntegral.integral_mono_on hd ((hv.const_mul _).intervalIntegrable _ _)
    hu.intervalIntegrable (fun t ht => (hl t ht).1),
    intervalIntegral.integral_mono_on hd hu.intervalIntegrable
      ((hv.div_const _).intervalIntegrable _ _) (fun t ht => (hl t ht).2)⟩

end Island

end Fusion.Transport
