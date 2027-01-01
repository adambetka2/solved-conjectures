module

public import FiniteGLR.TwistedStatement

@[expose] public section

set_option autoImplicit false
noncomputable section

open Real MeasureTheory

namespace FiniteGLR.Collar

theorem turn_pos : 0 < turn := mul_pos (by norm_num) pi_pos

@[simp] theorem wave_zero (q : ℝ) : wave q 0 = 1 := by simp [wave]

@[simp] theorem zero_wave (θ : ℝ) : wave 0 θ = 1 := by simp [wave]

@[simp] theorem norm_wave (q θ : ℝ) : ‖wave q θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem wave_add (q p θ : ℝ) : wave (q + p) θ = wave q θ * wave p θ := by
  simp only [wave, add_mul, Complex.ofReal_add, Complex.exp_add]

theorem wave_neg (q θ : ℝ) : wave (-q) θ = (wave q θ)⁻¹ := by
  simp [wave, Complex.exp_neg]

@[simp] theorem wave_int (m : ℤ) : wave m turn = 1 := by
  unfold wave turn
  push_cast
  rw [mul_assoc]
  exact Complex.exp_int_mul_two_pi_mul_I m

theorem wave_shift (q : ℝ) (m : ℤ) : wave (q + m) turn = wave q turn := by
  rw [wave_add, wave_int, mul_one]

theorem wave_full {z : ℂ} (hz : ‖z‖ = 1) : ∃ q, wave q turn = z := by
  refine ⟨z.arg / turn, ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  rwa [wave, div_mul_cancel₀ _ turn_pos.ne']

theorem wave_half : wave (1 / 2) turn = -1 := by
  rw [wave, turn, show 1 / 2 * (2 * π) = π by ring, Complex.exp_pi_mul_I]

theorem gap_le (q : ℝ) (m : ℤ) : gap q ≤ |q + m| := by
  simpa [gap] using round_le q (-m)

theorem gap_lt (q : ℝ) : gap q < 1 / 2 ↔ wave q turn ≠ -1 := by
  let x : ℝ := q - ↑(round q)
  have he : wave x turn = wave q turn := by simpa [x, sub_eq_add_neg] using wave_shift q (-round q)
  change |x| < 1 / 2 ↔ _
  constructor
  · intro hx h
    have hg : wave (x - 1 / 2) turn = 1 := by
      rw [sub_eq_add_neg, wave_add, he, h, wave_neg, wave_half]
      norm_num
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hg
    have hu : ((↑(x - 1 / 2 : ℝ)) : ℂ) * (↑turn * Complex.I) =
        (↑(↑m : ℝ) : ℂ) * (↑turn * Complex.I) := by
      rw [← mul_assoc, ← Complex.ofReal_mul, hm]
      simp [turn]
    have hm' := Complex.ofReal_inj.mp (mul_right_cancel₀
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr turn_pos.ne') Complex.I_ne_zero) hu)
    obtain ⟨a,b⟩ := abs_lt.mp hx
    have h₁ : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith)
    have h₂ : m < 0 := by exact_mod_cast (show (m : ℝ) < 0 by linarith)
    omega
  · intro hw
    have h : |x| ≤ 1 / 2 := abs_sub_round q
    refine lt_of_le_of_ne h ?_
    intro h'
    apply hw
    rw [← he]
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp h' with hq | hq
    · rw [hq, wave_half]
    · rw [hq, wave_neg, wave_half]
      norm_num

theorem wave_derivative (q θ : ℝ) :
    HasDerivAt (wave q) (↑q * Complex.I * wave q θ) θ := by
  have h := (((hasDerivAt_id' θ).const_mul q).ofReal_comp.mul_const Complex.I).cexp
  unfold wave
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

@[fun_prop] theorem continuous_wave (q : ℝ) : Continuous (wave q) :=
  continuous_iff_continuousAt.mpr fun θ => (wave_derivative q θ).continuousAt

def coeff (q : ℝ) (f : ℝ → ℂ) (m : ℤ) : ℂ :=
  (↑turn : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..turn, wave (-(q + m)) θ * f θ

theorem coeff_eq (q : ℝ) (f : ℝ → ℂ) (m : ℤ) :
    coeff q f m = AddCircle.fourierCoeffOn turn_pos (fun θ => wave (-q) θ * f θ) m := by
  rw [AddCircle.fourierCoeffOn_eq_integral, coeff, sub_zero, one_div, Complex.real_smul,
    Complex.ofReal_inv]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [smul_eq_mul, ← mul_assoc, show -(q + (m : ℝ)) = -↑m + -q by ring, wave_add]
  congr 2
  rw [AddCircle.fourier_coe_apply]
  unfold wave turn
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

theorem parseval (q : ℝ) {f : ℝ → ℂ} (hf : Continuous f) :
    HasSum (fun m => ‖coeff q f m‖ ^ 2) (turn⁻¹ * mass f) := by
  have h : Continuous (fun θ => wave (-q) θ * f θ) := (continuous_wave _).mul hf
  have hm := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mpr
    ((h.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self :
      IntegrableOn _ (Set.Ioc 0 turn) volume)
  simpa only [coeff_eq, mass, sub_zero, smul_eq_mul, norm_mul, norm_wave, one_mul] using
    AddCircle.hasSum_sq_fourierCoeffOn turn_pos hm

theorem coeff_derivative {q : ℝ} {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (ht : f turn = wave q turn * f 0) (m : ℤ) :
    coeff q (deriv f) m = ↑(q + (m : ℝ)) * Complex.I * coeff q f m := by
  let p := -(q + (m : ℝ))
  let a : ℂ := ↑(q + (m : ℝ)) * Complex.I
  let g := fun θ => wave p θ * f θ
  let v := fun θ => wave p θ * deriv f θ
  have hc : Continuous g := (continuous_wave _).mul hf.continuous
  have hd : Continuous v := (continuous_wave _).mul (hf.continuous_deriv le_rfl)
  have he (θ : ℝ) : HasDerivAt g (v θ - a * g θ) θ := by
    have h := (wave_derivative p θ).mul ((hf.differentiable one_ne_zero θ).hasDerivAt)
    convert h using 1
    dsimp [v,g,p,a]
    push_cast
    ring
  have hb : g turn = g 0 := by
    dsimp [g,p]
    rw [wave_neg, wave_shift, ht, ← mul_assoc, inv_mul_cancel₀ (by
      simp only [wave, ne_eq, Complex.exp_ne_zero, not_false_eq_true]), wave_zero]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := turn)
    (fun θ _ => he θ) ((hd.sub (continuous_const.mul hc)).intervalIntegrable _ _)
  rw [hb, sub_self, intervalIntegral.integral_sub (g := fun θ => a * g θ) (hd.intervalIntegrable _ _)
    ((continuous_const.mul hc).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    sub_eq_zero] at hi
  change (↑turn : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..turn, v θ) =
    a * ((↑turn : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..turn, g θ)
  rw [hi]
  ring

theorem angular_parseval {q : ℝ} {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (ht : f turn = wave q turn * f 0) :
    HasSum (fun m : ℤ => (q + m) ^ 2 * ‖coeff q f m‖ ^ 2) (turn⁻¹ * mass (deriv f)) := by
  simpa only [coeff_derivative hf ht, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs] using parseval q (hf.continuous_deriv le_rfl)

theorem coeff_zero (f : ℝ → ℂ) :
    coeff 0 f 0 = (↑turn : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..turn, f θ := by
  simp [coeff]

theorem wave_mean {m : ℤ} (hm : m ≠ 0) :
    (∫ θ in (0 : ℝ)..turn, wave m θ) = 0 := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := turn)
    (fun θ _ => wave_derivative (m : ℝ) θ)
    ((continuous_const.mul (continuous_wave _)).intervalIntegrable _ _)
  rw [wave_int, wave_zero, sub_self, intervalIntegral.integral_const_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (by simp [hm, Complex.I_ne_zero])

end FiniteGLR.Collar
end
