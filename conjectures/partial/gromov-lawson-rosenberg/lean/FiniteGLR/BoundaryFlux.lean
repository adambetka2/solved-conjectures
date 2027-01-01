module

public import FiniteGLR.HalfWave

@[expose] public section

set_option autoImplicit false
noncomputable section

open Real MeasureTheory

namespace FiniteGLR.Collar.Bipolar

open Set Filter Topology
open scoped ContDiff

variable {f g : Profile} {T : ℝ}

variable {d a p t θ : ℝ}

theorem cosh_strict (ht : t ≠ 0) : 1 < cosh t := by
  have he := cosh_lt_cosh.mpr (show |(0:ℝ)| < |t| by simpa using abs_pos.mpr ht)
  simpa using he

theorem denom_pos (ht : t ≠ 0) (θ : ℝ) : 0 < denom t θ :=
  sub_pos.mpr ((cos_le_one _).trans_lt (cosh_strict ht))

theorem tanh_lower (hT : 1 ≤ T) : 1/2 ≤ tanh T := by
  have h := add_one_le_exp (2*T)
  rw [two_mul,exp_add] at h
  rw [tanh_eq, le_div_iff₀ (by positivity)]
  have he : exp T * exp (-T) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  apply (mul_le_mul_iff_right₀ (exp_pos T)).mp
  linarith

theorem focus_pos (hd : 0 < d) (hT : 0 < T) : 0 < focus d T := by
  unfold focus
  rw [tanh_eq_sinh_div_cosh]
  exact mul_pos hd (div_pos (sinh_pos_iff.mpr hT) (cosh_pos _))

theorem radius_pos (hd : 0 < d) (T : ℝ) : 0 < radius d T := div_pos hd (cosh_pos _)

theorem scale_bound (ha : 0 < a) (hT : 0 < T) (θ : ℝ) :
    a / cosh T + a / cosh T ^ 2 * cos θ ≤ scale a T θ := by
  have hc := cosh_pos T
  have hh : 0 < cosh T - cos θ := denom_pos hT.ne' θ
  rw [scale,denom]
  field_simp
  nlinarith [sq_nonneg (cos θ)]

theorem continuous_scale (a : ℝ) (ht : t ≠ 0) : Continuous (scale a t) :=
  continuous_const.div (continuous_const.sub continuous_cos) (fun θ => (denom_pos ht θ).ne')

theorem scale_integral (ha : 0 < a) (hT : 0 < T) :
    2 * π * (a / cosh T) ≤ ∫ θ in -π..π, scale a T θ := by
  have hc : Continuous (fun θ => a / cosh T ^ 2 * cos θ) := continuous_const.mul continuous_cos
  have hh : (∫ θ in -π..π, cos θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hasDerivAt_sin θ)
      (continuous_cos.intervalIntegrable _ _), sin_neg,sin_pi]
    ring
  refine le_trans (b := ∫ θ in -π..π, a / cosh T + a / cosh T ^ 2 * cos θ) ?_ ?_
  · rw [intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,hh,intervalIntegral.integral_const,smul_eq_mul]
    exact le_of_eq (by ring)
  · exact intervalIntegral.integral_mono_on (neg_le_self pi_pos.le)
      ((continuous_const.add hc).intervalIntegrable _ _)
      ((continuous_scale _ hT.ne').intervalIntegrable _ _) (fun θ _ => scale_bound ha hT θ)

theorem edge_mass (hf : Cutoff f) (hT : 1 ≤ T) (d : ℝ) :
    boundaryMass d T (trial f) =
      (cosh T + 1) * ∫ θ in -π..π, scale (focus d T) T θ := by
  unfold boundaryMass
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  have hp : 1 / 2 < max |T| |θ| :=
    (show 1 / 2 < |T| by linarith [le_abs_self T]).trans_le (le_max_left _ _)
  rw [norm_trial,norm_trial,hf.far T θ hp,hf.far (-T) θ (by rwa [abs_neg]),base_neg,base_sq]
  ring

theorem edge_bound (hf : Cutoff f) (hT : 1 ≤ T) (hd : 0 < d) :
    4 * π * sinh T + 2 * π ≤ 2 / radius d T * boundaryMass d T (trial f) := by
  have ht : 0 < T := by linarith
  have hc := cosh_pos T
  have hr := radius_pos hd T
  rw [edge_mass hf hT, ← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (scale_integral (focus_pos hd ht) ht)
    (show 0 ≤ 2 / radius d T * (cosh T + 1) by positivity))
  calc
    _ ≤ 4 * π * sinh T + 4 * π * tanh T := by
      have hh := mul_le_mul_of_nonneg_left (tanh_lower hT) pi_pos.le
      linarith
    _ = _ := by
      rw [radius,focus,tanh_eq_sinh_div_cosh]
      field_simp
      ring

end FiniteGLR.Collar.Bipolar
end
