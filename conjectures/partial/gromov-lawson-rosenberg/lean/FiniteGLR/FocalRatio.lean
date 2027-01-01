module

public import FiniteGLR.BoundaryFlux
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

set_option autoImplicit false
noncomputable section

open Real MeasureTheory

namespace FiniteGLR.Collar.Bipolar

open Set Filter Topology
open scoped ContDiff

variable {f g : Profile} {T : ℝ}

variable {d a p t θ : ℝ}

def ratio (a : ℝ) (z : ℂ) : ℂ := (z + a) / (z - a)

def strip (T : ℝ) := (Icc (-T) T ×ˢ Ioc (-π) π) \ {(0,0)}

def annulus (T : ℝ) := {w : ℂ | exp (-T) ≤ ‖w‖ ∧ ‖w‖ ≤ exp T ∧ w ≠ 1}

def polar (t θ : ℝ) := Complex.exp ⟨t,θ⟩

theorem focal_identity (d T : ℝ) : focus d T ^ 2 + radius d T ^ 2 = d ^ 2 := by
  rw [focus,radius,tanh_eq_sinh_div_cosh]
  have hc := cosh_pos T
  field_simp
  rw [cosh_sq]

theorem focal_product (d T : ℝ) :
    (exp T ^ 2 + 1) * focus d T = (exp T ^ 2 - 1) * d := by
  have he : exp T * exp (-T) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hp := exp_pos T
  have hm := exp_pos (-T)
  rw [focus,tanh_eq]
  field_simp
  linear_combination -2 * d * exp T * he

theorem focal_right (z : ℂ) (d T : ℝ) :
    exp T ^ 2 * ‖z - focus d T‖ ^ 2 - ‖z + focus d T‖ ^ 2 =
      (exp T ^ 2 - 1) * (‖z - d‖ ^ 2 - radius d T ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,add_zero]
  linear_combination (exp T ^ 2 - 1) * focal_identity d T - 2 * z.re * focal_product d T

theorem focal_left (z : ℂ) (d T : ℝ) :
    exp T ^ 2 * ‖z + focus d T‖ ^ 2 - ‖z - focus d T‖ ^ 2 =
      (exp T ^ 2 - 1) * (‖z + d‖ ^ 2 - radius d T ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,add_zero]
  linear_combination (exp T ^ 2 - 1) * focal_identity d T + 2 * z.re * focal_product d T

theorem exterior_iff (hd : 0 < d) (hT : 0 < T) (z : ℂ) :
    z ∈ DiskExterior d T ↔
      ‖z + focus d T‖ ≤ exp T * ‖z - focus d T‖ ∧
      ‖z - focus d T‖ ≤ exp T * ‖z + focus d T‖ := by
  have ht : 1 < exp T := by simpa using exp_lt_exp.mpr hT
  have hh : 0 < exp T ^ 2 - 1 := by nlinarith
  have hr := radius_pos hd T
  have h (x y b : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b)
      (he : exp T ^ 2 * x ^ 2 - y ^ 2 = (exp T ^ 2 - 1) * (b ^ 2 - radius d T ^ 2)) :
      radius d T ≤ b ↔ y ≤ exp T * x := by
    rw [← sq_le_sq₀ hr.le hb, ← sq_le_sq₀ hy (mul_nonneg (exp_pos T).le hx),
      ← sub_nonneg, ← sub_nonneg (b := y ^ 2),mul_pow,he]
    exact (mul_nonneg_iff_of_pos_left hh).symm
  exact and_congr (h _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (focal_right z d T))
    (h _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (focal_left z d T))

variable {z w : ℂ}

theorem ratio_not_one (ha : 0 < a) (z : ℂ) : ratio a z ≠ 1 := by
  by_cases h : z - (a : ℂ) = 0
  · simp [ratio,h]
  · rw [ratio,ne_eq,div_eq_one_iff_eq h]
    intro he
    have := congrArg Complex.re he
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re] at this
    linarith

theorem exterior_band (hd : 0 < d) (hT : 0 < T) (z : ℂ) :
    z ∈ DiskExterior d T ↔ ratio (focus d T) z ∈ annulus T := by
  rw [exterior_iff hd hT z]
  set a := focus d T
  have ha := focus_pos hd hT
  have hu := ratio_not_one ha z
  change _ ↔ exp (-T) ≤ ‖ratio a z‖ ∧ ‖ratio a z‖ ≤ exp T ∧ ratio a z ≠ 1
  by_cases hz : z - (a : ℂ) = 0
  · have hh : z + (a : ℂ) ≠ 0 := by
      rw [sub_eq_zero.mp hz]
      rw [← two_mul]
      exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ha.ne')
    simp [ratio,hz,hh,not_le_of_gt (exp_pos (-T))]
  · have hp := norm_pos_iff.mpr hz
    rw [and_iff_left hu,ratio,norm_div,exp_neg,le_div_iff₀ hp,div_le_iff₀ hp,
      inv_mul_le_iff₀ (exp_pos _)]
    exact and_comm

theorem ratio_eq (ha : 0 < a)
    (h : (w - 1) * z = (a : ℂ) * (w + 1)) : ratio a z = w := by
  have hh : w * (z - a) = z + a := by linear_combination h
  have hz : z - (a : ℂ) ≠ 0 := by
    intro he
    rw [he,mul_zero,sub_eq_zero.mp he] at hh
    rw [← two_mul] at hh
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ha.ne') hh.symm
  exact (div_eq_iff hz).mpr hh.symm

theorem ratio_injective (ha : 0 < a) (hz : ratio a z ≠ 0)
    (hw : ratio a z = ratio a w) : z = w := by
  have hz₀ : z - (a : ℂ) ≠ 0 := by intro h; simp [ratio,h] at hz
  have hw₀ : w - (a : ℂ) ≠ 0 := by intro h; rw [hw] at hz; simp [ratio,h] at hz
  rw [ratio,ratio,div_eq_div_iff hz₀ hw₀] at hw
  apply mul_left_cancel₀ (show (2 : ℂ) * (a : ℂ) ≠ 0 from
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ha.ne'))
  linear_combination -hw

theorem polar_band (ht : t ∈ Icc (-T) T) (hθ : θ ∈ Ioc (-π) π)
    (h : (t,θ) ≠ ((0,0) : ℝ × ℝ)) : polar t θ ∈ annulus T := by
  rw [annulus,mem_ofPred,polar,Complex.norm_exp]
  refine ⟨exp_le_exp.mpr ht.1,exp_le_exp.mpr ht.2,?_⟩
  intro he
  have hl := Complex.log_exp (x := ⟨t,θ⟩) hθ.1 hθ.2
  rw [he,Complex.log_one] at hl
  exact h (Prod.ext (congrArg Complex.re hl.symm) (congrArg Complex.im hl.symm))

theorem polar_bijective (T : ℝ) :
    Set.BijOn (Function.uncurry polar) (strip T) (annulus T) := by
  refine ⟨fun (t,θ) h => polar_band h.1.1 h.1.2 h.2,?_,?_⟩
  · rintro ⟨s,θ⟩ hs ⟨t,φ⟩ ht he
    change Complex.exp ⟨s,θ⟩ = Complex.exp ⟨t,φ⟩ at he
    have h := congrArg Complex.log he
    rw [Complex.log_exp (x := ⟨s,θ⟩) hs.1.2.1 hs.1.2.2,
      Complex.log_exp (x := ⟨t,φ⟩) ht.1.2.1 ht.1.2.2] at h
    exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)
  · rintro w ⟨hl,hu,hw⟩
    have hw₀ := norm_pos_iff.mp ((exp_pos _).trans_le hl)
    have he := Complex.exp_log hw₀
    have hn := congrArg norm he
    rw [Complex.norm_exp] at hn
    refine ⟨((Complex.log w).re,(Complex.log w).im),⟨⟨⟨exp_le_exp.mp (hl.trans_eq hn.symm),
      exp_le_exp.mp (hn.trans_le hu)⟩,?_⟩,?_⟩,he⟩
    · rw [Complex.log_im]
      exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
    · intro h
      have hh : Complex.log w = 0 := Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
      rw [hh,Complex.exp_zero] at he
      exact hw he.symm

theorem denom_strip (hθ : θ ∈ Ioc (-π) π) (h : (t,θ) ≠ ((0,0) : ℝ × ℝ)) :
    0 < denom t θ := by
  by_cases ht : t = 0
  · have hθ₀ : θ ≠ 0 := fun hh => h (Prod.ext ht hh)
    have hc := cos_lt_cos_of_nonneg_of_le_pi le_rfl (abs_le.mpr ⟨hθ.1.le,hθ.2⟩)
      (abs_pos.mpr hθ₀)
    rw [cos_abs,cos_zero] at hc
    rw [denom,ht,cosh_zero]
    exact sub_pos.mpr hc
  · exact denom_pos ht _

theorem location_ratio (ha : 0 < a) (hh : 0 < denom t θ) :
    ratio a (location a t θ) = polar t θ := by
  apply ratio_eq ha
  have he : (cosh t - sinh t) * exp t = 1 := by
    rw [cosh_sub_sinh,← exp_add,neg_add_cancel,exp_zero]
  have hc := cosh_add_sinh t
  unfold location polar scale
  rw [denom] at hh ⊢
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,Complex.one_re,Complex.one_im,Complex.exp_re,Complex.exp_im,
      mul_zero,zero_mul,add_zero,sub_zero,mul_one,zero_sub]
    field_simp
    linear_combination -cos θ * he + exp t * sin_sq_add_cos_sq θ - hc
  · simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,Complex.one_re,Complex.one_im,Complex.exp_re,Complex.exp_im,
      mul_zero,zero_mul,add_zero,sub_zero,mul_one,zero_sub]
    field_simp
    linear_combination -sin θ * he

theorem coordinates : Coordinates := by
  intro d T hd hT
  let F := Function.uncurry (location (focus d T))
  have ha := focus_pos hd hT
  have he (x : ℝ × ℝ) (hx : x ∈ strip T) :
      ratio (focus d T) (F x) = Function.uncurry polar x :=
    location_ratio ha (denom_strip hx.1.2 hx.2)
  have h := polar_bijective T
  change Set.BijOn F (strip T) (DiskExterior d T)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rw [exterior_band hd hT,he x hx]
    exact h.1 hx
  · intro x hx y hy hxy
    exact h.2.1 hx hy (by rw [← he _ hx,hxy,he _ hy])
  · intro z hz
    rw [exterior_band hd hT] at hz
    obtain ⟨x,hx,heq⟩ := h.2.2 hz
    exact ⟨x,hx,(ratio_injective ha (norm_pos_iff.mp ((exp_pos _).trans_le hz.1))
      ((he _ hx).trans heq).symm).symm⟩

end FiniteGLR.Collar.Bipolar
end
