module

public import FiniteGLR.PointCapacity

@[expose] public section

set_option autoImplicit false
noncomputable section

open Real MeasureTheory

namespace FiniteGLR.Collar.Bipolar

open Set Filter Topology
open scoped ContDiff

variable {f g : Profile} {T : ℝ}

variable {d a p t θ : ℝ}

def base (t : ℝ) : ℝ := cosh (t / 2)

def slope (t : ℝ) : ℝ := sinh (t / 2) / 2

def trial (v : Profile) : Field := fun t θ => ↑(base t * v t θ) * wave (1 / 2) θ

theorem base_pos (t : ℝ) : 0 < base t := cosh_pos _

theorem base_sq (t : ℝ) : base t ^ 2 = (cosh t + 1) / 2 := by
  have he := cosh_two_mul (t/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at he
  unfold base
  linarith [cosh_sq (t / 2)]

theorem base_flux (t : ℝ) : 4 * (base t * slope t) = sinh t := by
  have he := sinh_two_mul (t/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at he
  rw [base,slope,he]
  ring

@[simp] theorem base_neg (t : ℝ) : base (-t) = base t := by simp [base,neg_div]

theorem base_deriv (t : ℝ) : HasDerivAt base (slope t) t := by
  unfold base
  simpa only [slope, mul_one_div] using ((hasDerivAt_id' t).div_const 2).cosh

theorem slope_deriv (t : ℝ) : HasDerivAt slope (base t / 4) t := by
  have h := (((hasDerivAt_id' t).div_const 2).sinh).div_const 2
  unfold slope
  convert h using 1
  unfold base
  ring

@[fun_prop] theorem continuous_base : Continuous base :=
  continuous_iff_continuousAt.mpr fun t => (base_deriv t).continuousAt

@[fun_prop] theorem continuous_slope : Continuous slope :=
  continuous_iff_continuousAt.mpr fun t => (slope_deriv t).continuousAt

theorem norm_trial (v : Profile) (t θ : ℝ) : ‖trial v t θ‖ ^ 2 = base t ^ 2 * v t θ ^ 2 := by
  simp [trial,Complex.norm_real, mul_pow]

theorem trial_radial (hf : Smooth f) (t θ : ℝ) :
    radial (trial f) t θ = ↑(slope t * f t θ + base t * dx f t θ) * wave (1/2) θ :=
  (((base_deriv t).mul (smooth_dx hf t θ)).ofReal_comp.mul_const _).deriv

theorem trial_angular (hf : Smooth f) (t θ : ℝ) :
    angular (trial f) t θ =
      (↑(base t * dy f t θ) + ↑(base t * f t θ / 2) * Complex.I) * wave (1/2) θ := by
  have h := (((smooth_dy hf t θ).const_mul (base t)).ofReal_comp.mul
    (wave_derivative (1/2) θ)).deriv
  rw [Pi.mul_def] at h
  unfold angular trial
  rw [h]
  push_cast
  ring

theorem angular_norm (hf : Smooth f) (t θ : ℝ) :
    ‖angular (trial f) t θ‖ ^ 2 =
      (base t * dy f t θ) ^ 2 + (base t * f t θ / 2) ^ 2 := by
  rw [trial_angular hf, norm_mul, norm_wave, mul_one, Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two]

theorem radial_norm (hf : Smooth f) (t θ : ℝ) :
    ‖radial (trial f) t θ‖ ^ 2 = (slope t * f t θ + base t * dx f t θ) ^ 2 := by
  rw [trial_radial hf, norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem seam_wave : wave (1 / 2) π = -wave (1 / 2) (-π) := by
  have h := wave_half
  rw [wave, turn, show 1 / 2 * (2 * π) = 1 / 2 * π + 1 / 2 * π by ring,
    Complex.ofReal_add, add_mul, Complex.exp_add] at h
  have he : wave (1/2) π * wave (1/2) π = -1 := h
  have hn : wave (1/2) (-π) = (wave (1/2) π)⁻¹ := by simp [wave,Complex.exp_neg]
  rw [hn, ← neg_one_mul, ← he, mul_assoc, mul_inv_cancel₀ (by simp [wave]), mul_one]

theorem trial_test (hf : Cutoff f) : Test (trial f) := by
  have hu : ContDiff ℝ ∞ (fun x : ℝ × ℝ => f x.1 x.2) := hf.smooth
  have hp : (1:ℝ) / 2 < π := by linarith [pi_one]
  have h₁ (t : ℝ) : 1 / 2 < max |t| |π| := (hp.trans_le (le_abs_self _)).trans_le (le_max_right _ _)
  have h₂ (t : ℝ) : 1 / 2 < max |t| |-π| := by rw [abs_neg]; exact h₁ _
  refine ⟨?_,?_,?_,?_⟩
  · simp only [Function.uncurry_def, trial, base, wave]
    have hreal : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
    fun_prop
  · intro t
    rw [trial,trial,hf.far _ _ (h₁ t),hf.far _ _ (h₂ t),seam_wave,mul_neg]
  · intro t
    rw [trial_angular hf.smooth,trial_angular hf.smooth,hf.far _ _ (h₁ t),hf.far _ _ (h₂ t),
      seam_wave, mul_neg]
    simp [dy,(hf.outside (h₁ t)).fderiv_eq,(hf.outside (h₂ t)).fderiv_eq]
  · obtain ⟨ε,hε,he⟩ := hf.near
    refine ⟨ε,hε,fun t θ ht hθ => ?_⟩
    simp [trial, he t θ (max_lt ht hθ)]

def costDensity (f : Profile) : Profile :=
  fun t θ => 4 * (‖radial (trial f) t θ‖ ^ 2 + ‖angular (trial f) t θ‖ ^ 2)

def weighted (f : Profile) : Profile := fun t θ => 4 * base t ^ 2 * gradSq f t θ

def flux (f : Profile) (t θ : ℝ) : ℝ := sinh t * f t θ ^ 2

theorem flux_deriv (hf : Smooth f) (t θ : ℝ) :
    HasDerivAt (fun s => flux f s θ) (costDensity f t θ - weighted f t θ) t := by
  have h := (hasDerivAt_sinh t).mul ((smooth_dx hf t θ).pow 2)
  unfold flux
  convert h using 1
  rw [costDensity,weighted,angular_norm hf,radial_norm hf,gradSq,← base_flux,
    show cosh t = base t ^ 2 + 4 * slope t ^ 2 by
      unfold base slope
      have hh := cosh_two_mul (t/2)
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hh
      rw [hh]
      ring]
  simp only [Pi.pow_apply]
  ring

theorem joint_weighted (hf : Smooth f) : Joint (weighted f) :=
  Continuous.mul (continuous_const.mul ((continuous_base.comp continuous_fst).pow _))
    (joint_gradSq hf)

theorem joint_costDensity (hf : Smooth f) : Joint (costDensity f) := by
  have h : Continuous (Function.uncurry f) := ContDiff.continuous hf
  have hx : Continuous (Function.uncurry (dx f)) := joint_dx hf
  have hy : Continuous (Function.uncurry (dy f)) := joint_dy hf
  simp only [Joint, Function.uncurry_def, costDensity, radial_norm hf, angular_norm hf] at *
  fun_prop

theorem flux_end (hf : Cutoff f) (hT : 1 ≤ T) (θ : ℝ) :
    flux f T θ - flux f (-T) θ = 2 * sinh T := by
  have hp : 1 / 2 < max |T| |θ| :=
    (show 1 / 2 < |T| by linarith [le_abs_self T]).trans_le (le_max_left _ _)
  rw [flux,flux,hf.far T θ hp,hf.far (-T) θ (by rwa [abs_neg]),sinh_neg]
  ring

theorem trial_energy (hf : Cutoff f) (hT : 1 ≤ T) :
    4 * (box T fun t θ => ‖radial (trial f) t θ‖ ^ 2 + ‖angular (trial f) t θ‖ ^ 2) =
      4 * π * sinh T + box T (weighted f) := by
  have h₁ := joint_costDensity hf.smooth
  have h₂ := joint_weighted hf.smooth
  have he (θ : ℝ) : (∫ t in -T..T, costDensity f t θ) =
      2 * sinh T + ∫ t in -T..T, weighted f t θ := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := -T) (b := T) (fun t _ => flux_deriv hf.smooth t θ)
      (((h₁.left θ).sub (h₂.left θ)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_sub ((h₁.left θ).intervalIntegrable _ _)
      ((h₂.left θ).intervalIntegrable _ _), flux_end hf hT] at hh
    exact sub_eq_iff_eq_add.mp hh
  rw [← box_mul]
  change box T (costDensity f) = _
  unfold box
  simp_rw [he]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((h₂.inner T).intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem small_weighted (hf : Cutoff f) (hT : 1 ≤ T) :
    box T (weighted f) ≤ (4 * base 1 ^ 2) * box T (gradSq f) := by
  rw [← box_mul]
  refine box_mono (by linarith) (joint_weighted hf.smooth)
    (Continuous.mul continuous_const (joint_gradSq hf.smooth)) ?_
  intro t _ θ _
  by_cases h : 1 / 2 < max |t| |θ|
  · simp [weighted,hf.small t θ h]
  · have hh := (le_max_left _ _).trans (not_lt.mp h)
    have hc : base t ≤ base 1 := by
      apply cosh_le_cosh.mpr
      rw [abs_div,abs_div]
      apply div_le_div_of_nonneg_right _ (abs_nonneg _)
      simpa using hh.trans (by norm_num : (1:ℝ) / 2 ≤ 1)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (base_pos t).le hc 2) (by norm_num))
      (gradSq_nonneg _ _ _)

end FiniteGLR.Collar.Bipolar
end
