module

public import FiniteGLR.FocalRatio
public import FiniteGLR.TrialSupport

@[expose] public section

set_option autoImplicit false
noncomputable section

open Real MeasureTheory

namespace FiniteGLR.Collar.Bipolar

open Set Filter Topology
open scoped ContDiff

variable {f g : Profile} {T : ℝ}

variable {d a p t θ : ℝ}

def tangent (a t θ : ℝ) : ℂ :=
  (↑(a * (1 - cosh t * cos θ) / denom t θ ^ 2 : ℝ) : ℂ) +
  (↑(a * (sinh t * sin θ) / denom t θ ^ 2 : ℝ) : ℂ) * Complex.I

theorem location_dx (a : ℝ) (hh : 0 < denom t θ) :
    HasDerivAt (fun s => location a s θ) (tangent a t θ) t := by
  have hd := (hasDerivAt_cosh t).sub_const (cos θ)
  have he := (hasDerivAt_const t a).div hd hh.ne'
  have h := (he.mul (hasDerivAt_sinh t)).ofReal_comp.sub
    ((he.mul_const (sin θ)).ofReal_comp.mul_const Complex.I)
  unfold location scale denom
  rw [denom] at hh
  convert h using 1
  · simp only [Pi.div_apply]
    rw [tangent,denom,(@sub_eq_add_neg ℂ _ _ _), ← neg_mul,← Complex.ofReal_neg]
    congr 2
    · field_simp
      linear_combination -a * cosh_sq_sub_sinh_sq t
    · simp only [Complex.ofReal_inj]
      field_simp
      ring

theorem location_dy (a : ℝ) (hh : 0 < denom t θ) :
    HasDerivAt (location a t) (tangent a t θ * Complex.I) θ := by
  have hd := (hasDerivAt_cos θ).const_sub (cosh t)
  have he := (hasDerivAt_const θ a).div hd hh.ne'
  have h := (he.mul_const (sinh t)).ofReal_comp.sub
    ((he.mul (hasDerivAt_sin θ)).ofReal_comp.mul_const Complex.I)
  unfold location scale denom
  rw [denom] at hh
  convert h using 1
  · simp only [Pi.div_apply]
    rw [tangent,denom, add_mul, mul_assoc,Complex.I_mul_I,mul_neg_one,add_comm,
      (@sub_eq_add_neg ℂ _ _ _),← neg_mul,← Complex.ofReal_neg,← Complex.ofReal_neg]
    congr 2
    · field_simp
      ring
    · rw [Complex.ofReal_inj]
      field_simp
      linear_combination -a * sin_sq_add_cos_sq θ

theorem tangent_norm (ha : 0 < a) (hh : 0 < denom t θ) :
    ‖tangent a t θ‖ = scale a t θ := by
  have hs : 0 < scale a t θ := div_pos ha hh
  apply (sq_eq_sq₀ (norm_nonneg _) hs.le).mp
  rw [tangent,scale,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,add_zero,zero_add,mul_one,sub_zero]
  field_simp
  rw [denom]
  linear_combination (cos θ ^ 2 - 1) * (cosh_sq_sub_sinh_sq t) + (sinh t ^ 2) * sin_sq_add_cos_sq θ

theorem circle_formula (d : ℝ) (hh : 0 < denom t θ) :
    (↑(scale (focus d t) t θ) : ℂ) * (↑d - location (focus d t) t θ) =
      ↑(radius d t) * tangent (focus d t) t θ := by
  have hc := cosh_pos t
  rw [location,tangent,scale,focus,radius,tanh_eq_sinh_div_cosh,denom] at *
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,mul_zero,zero_mul,add_zero,sub_zero,mul_one,zero_sub]
    field_simp
    linear_combination d ^ 2 * sinh t * cosh_sq_sub_sinh_sq t
  · simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,mul_zero,zero_mul,add_zero,sub_zero,mul_one,zero_sub,zero_add]
    field_simp

theorem circle_distance (ha : 0 < focus d t) (hh : 0 < denom t θ) :
    ‖location (focus d t) t θ - d‖ = |radius d t| := by
  have hs : 0 < scale (focus d t) t θ := div_pos ha hh
  have he := congrArg norm (circle_formula d hh)
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,Complex.norm_real,
    Real.norm_eq_abs,tangent_norm ha hh,norm_sub_rev,mul_comm (|radius d t|)] at he
  exact mul_left_cancel₀ hs.ne' he

theorem boundary_circles (hd : 0 < d) (hT : 0 < T) (θ : ℝ) :
    ‖location (focus d T) T θ - d‖ = radius d T ∧
    ‖location (focus d T) (-T) θ + d‖ = radius d T := by
  have hf := focus_pos hd hT
  have hr := radius_pos hd T
  have hs : focus (-d) (-T) = focus d T := by simp [focus,tanh_eq_sinh_div_cosh,neg_div]
  refine ⟨(circle_distance hf (denom_pos hT.ne' θ)).trans (abs_of_pos hr),?_⟩
  have he := circle_distance (d := -d) (t := -T) (by rwa [hs]) (denom_pos (neg_ne_zero.mpr hT.ne') θ)
  rw [hs,Complex.ofReal_neg,sub_neg_eq_add,show radius (-d) (-T) = -radius d T by
    simp [radius,neg_div],abs_neg,abs_of_pos hr] at he
  exact he

theorem normal_derivative (b r a t θ : ℝ) (h : 0 < denom t θ) :
    HasDerivAt (fun φ => ((↑b : ℂ) - location a t φ) / ↑r)
      (↑(-1 / r) * (tangent a t θ * Complex.I)) θ := by
  convert ((location_dy a h).const_sub (b : ℂ)).div_const (r : ℂ) using 1
  push_cast
  ring

end FiniteGLR.Collar.Bipolar
end
