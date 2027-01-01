module

public import CoverEntropy.RadialEnvelope

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy

open Finset Filter Topology Real

variable {d : ℕ}

theorem upper_parameters (hd : 3 ≤ d) {v : ℝ} (hv : speed d < v) :
    ∃ a c : ℝ, 1 < a ∧ 0 ≤ c ∧
      a + c ≤ radialMoment d a * (1+c) ∧ c ≤ radialMoment d a * c ∧
      radialMoment d a - 1 - v * log a < 0 := by
  have hh : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : (0 : ℝ) < d := by linarith
  have h1 : (0 : ℝ) < d - (1 : ℝ) := by linarith
  have h2 : (0 : ℝ) < d - (2 : ℝ) := by linarith
  have hv0 : 0 < v := (show 0 < speed d from div_pos h2 h0).trans hv
  have hv' := (div_lt_iff₀ h0).mp hv
  have hu : 1 < (v*d+1)/((d : ℝ)-1) := (lt_div_iff₀ h1).mpr (by linarith)
  obtain ⟨a,ha,ha'⟩ := exists_between hu
  have ha0 := zero_lt_one.trans ha
  have he : radialMoment d a - 1 = (a-1)/(a*d) * ((d-1)*a-1) := by
    unfold radialMoment
    field_simp
    ring
  have hp : 0 < radialMoment d a - 1 := by
    rw [he]
    exact mul_pos (div_pos (by linarith) (mul_pos ha0 h0))
      (by nlinarith [mul_pos (sub_pos.mpr ha) h1])
  let c := (a-1)/(radialMoment d a - 1)
  have hc : 0 ≤ c := (div_pos (by linarith) hp).le
  have hmul : c * (radialMoment d a - 1) = a-1 := div_mul_cancel₀ _ hp.ne'
  refine ⟨a,c,ha,hc,by linarith,by linarith,?_⟩
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr ha0)
  rw [Real.log_inv] at hl
  have hs : (d-1)*a-1 < v*d := by linarith [(lt_div_iff₀ h1).mp ha']
  rw [he]
  have hineq := mul_lt_mul_of_pos_left hs (div_pos (sub_pos.mpr ha) (mul_pos ha0 h0))
  rw [show (a-1)/(a*d)*(v*d) = v*(1-a⁻¹) by field_simp] at hineq
  linarith [mul_le_mul_of_nonneg_left hl hv0.le]

theorem upper_envelope (hd : 3 ≤ d) {v : ℝ} (hv : speed d < v) :
    ∃ C c : ℝ, 0 < C ∧ c < 0 ∧ ∀ t : ℝ, ∃ E : Envelope d t,
      (∀ n, 0 ≤ E.level 0 n) ∧ (∀ n : ℕ, v*t ≤ n → 1 ≤ E.level 0 n) ∧
      E.price = C * Real.exp (t*c) := by
  obtain ⟨a,b,ha,hb,h1,h2,hc⟩ := upper_parameters hd hv
  have ha0 := zero_lt_one.trans ha
  refine ⟨1+b,_,by positivity,hc,fun t =>
    ⟨Envelope.geometric hd t ha0 hb (Real.exp_pos (-(v*t)*log a)).le h1 h2,?_,?_,?_⟩⟩
  · intro n
    simp only [Envelope.geometric,pow_zero,mul_one]
    positivity
  · intro n hn
    simp only [Envelope.geometric,pow_zero,mul_one]
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb)
      (Real.exp_pos (-(v*t)*log a)).le)
    rw [← Real.exp_log (pow_pos ha0 n),Real.log_pow,← Real.exp_add,Real.one_le_exp_iff]
    linarith [mul_le_mul_of_nonneg_right hn (Real.log_pos ha).le]
  · simp only [Envelope.geometric]
    rw [mul_comm _ (1+b),mul_assoc,← Real.exp_add]
    congr 2
    ring

theorem lower_envelope (hd : 3 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∃ C c : ℝ, 0 < C ∧ c < 0 ∧ ∀ T : ℝ, ∃ E : Envelope d ((1+η)*T),
      (∀ n, 0 ≤ E.level 0 n) ∧
      (∀ n : ℕ, (n : ℝ) ≤ speed d*T+1 → 1 ≤ E.level 0 n) ∧
      E.price = C * Real.exp (T*c) := by
  obtain ⟨a,ha,ha1,hc⟩ := negative_rate hd hη
  have hh : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have he : a ≤ radialMoment d a := by
    have hu := weight_sum hd
    have hv : 0 ≤ downWeight d := by unfold downWeight; positivity
    have hl : a ≤ 1/a := (le_div_iff₀ ha).mpr (by nlinarith)
    change a ≤ upWeight d * a + downWeight d / a
    rw [div_eq_mul_one_div (downWeight d)]
    nlinarith [mul_le_mul_of_nonneg_left hl hv,congrArg (· * a) hu]
  refine ⟨Real.exp (-log a),_,Real.exp_pos _,hc,fun T =>
    ⟨Envelope.geometric hd _ ha (le_refl 0) (Real.exp_pos (-(speed d*T+1)*log a)).le
      (by simpa) (by simp),?_,?_,?_⟩⟩
  · intro n
    simp only [Envelope.geometric,pow_zero,mul_one,add_zero]
    positivity
  · intro n hn
    simp only [Envelope.geometric,pow_zero,mul_one,add_zero]
    rw [← Real.exp_log (pow_pos ha n),Real.log_pow,← Real.exp_add,Real.one_le_exp_iff]
    linarith [mul_le_mul_of_nonpos_right hn (Real.log_nonpos ha.le ha1)]
  · simp only [Envelope.geometric,add_zero,mul_one]
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring

end CoverEntropy
end
