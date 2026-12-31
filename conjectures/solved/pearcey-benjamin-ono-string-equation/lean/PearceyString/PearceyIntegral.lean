module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

set_option autoImplicit false
noncomputable section

open Complex Filter MeasureTheory Set Topology

namespace PearceyString

def rayDir₁ : ℂ := exp (((-(7 * Real.pi / 8) : ℝ) : ℂ) * I)

def rayDir₂ : ℂ := exp (((-(3 * Real.pi / 8) : ℝ) : ℂ) * I)

def pearceyPhase (T Z ζ : ℂ) : ℂ := I * (ζ ^ 4 - T * ζ ^ 2 - Z * ζ)

def pearceyIntegrand (k : ℕ) (a e T Z : ℂ) (r : ℝ) : ℂ :=
  e * (-I * (a + (r : ℂ) * e)) ^ k * exp (pearceyPhase T Z (a + (r : ℂ) * e))

def pearceyRayMoment (k : ℕ) (a e T Z : ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), pearceyIntegrand k a e T Z r

def pearceyMoment (k : ℕ) (a T Z : ℂ) : ℂ :=
  -pearceyRayMoment k a rayDir₁ T Z + pearceyRayMoment k a rayDir₂ T Z

def pearceyTau (T Z : ℂ) : ℂ := pearceyMoment 0 0 T Z

def pearceyLambda (T Z : ℂ) : ℂ := 2 * I * (deriv (pearceyTau T) Z / pearceyTau T Z)

def pearceyU (T X : ℝ) : ℝ :=
  -2 * (deriv (pearceyTau (T : ℂ)) (X : ℂ) / pearceyTau (T : ℂ) (X : ℂ)).im

def pearceyV (T X : ℝ) : ℝ := (pearceyLambda (T : ℂ) (X : ℂ)).im

lemma norm_rayDir₁ : ‖rayDir₁‖ = 1 := by
  unfold rayDir₁
  simpa using Complex.norm_exp_ofReal_mul_I (-(7 * Real.pi / 8))

lemma norm_rayDir₂ : ‖rayDir₂‖ = 1 := by
  unfold rayDir₂
  simpa using Complex.norm_exp_ofReal_mul_I (-(3 * Real.pi / 8))

lemma mul_rayDir₁_pow_four : I * rayDir₁ ^ 4 = -1 := by
  unfold rayDir₁
  rw [← exp_natCast_mul]
  have h1 : ((4 : ℕ) : ℂ) * (((-(7 * Real.pi / 8) : ℝ) : ℂ) * I) =
      ((-2 : ℤ) : ℂ) * (2 * Real.pi * I) + (Real.pi : ℂ) / 2 * I := by
    push_cast
    ring
  rw [h1, exp_add, exp_int_mul_two_pi_mul_I, one_mul, exp_pi_div_two_mul_I]
  simp

lemma mul_rayDir₂_pow_four : I * rayDir₂ ^ 4 = -1 := by
  unfold rayDir₂
  rw [← exp_natCast_mul]
  have h1 : ((4 : ℕ) : ℂ) * (((-(3 * Real.pi / 8) : ℝ) : ℂ) * I) =
      ((-1 : ℤ) : ℂ) * (2 * Real.pi * I) + (Real.pi : ℂ) / 2 * I := by
    push_cast
    ring
  rw [h1, exp_add, exp_int_mul_two_pi_mul_I, one_mul, exp_pi_div_two_mul_I]
  simp

lemma rayDir₁_im_neg : rayDir₁.im < 0 := by
  unfold rayDir₁
  rw [exp_ofReal_mul_I_im, Real.sin_neg]
  have hpos : 0 < Real.sin (7 * Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

lemma rayDir₂_im_neg : rayDir₂.im < 0 := by
  unfold rayDir₂
  rw [exp_ofReal_mul_I_im, Real.sin_neg]
  have hpos : 0 < Real.sin (3 * Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

private lemma coeff_pow_le_quartic (k : ℕ) (hk : k ≤ 3) {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → A * r ^ k ≤ ε * r ^ 4 + C := by
  set R : ℝ := max 1 (A / ε)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 ≤ R := by linarith
  refine ⟨A * R ^ k, by positivity, fun r hr => ?_⟩
  rcases le_or_gt r R with h | h
  · have h1 : r ^ k ≤ R ^ k := pow_le_pow_left₀ hr h k
    have h2 : A * r ^ k ≤ A * R ^ k := mul_le_mul_of_nonneg_left h1 hA
    have h3 : 0 ≤ ε * r ^ 4 := by positivity
    linarith
  · have hr1 : 1 ≤ r := le_trans hR1 h.le
    have hAr : A ≤ ε * r := by
      have hdiv : A / ε ≤ r := le_trans (le_max_right _ _) h.le
      have := (div_le_iff₀ hε).mp hdiv
      linarith
    have hpow : r ^ k ≤ r ^ 3 := pow_le_pow_right₀ hr1 hk
    have hmul : A * r ^ k ≤ (ε * r) * r ^ 3 := by
      calc
        A * r ^ k ≤ A * r ^ 3 := mul_le_mul_of_nonneg_left hpow hA
        _ ≤ (ε * r) * r ^ 3 := mul_le_mul_of_nonneg_right hAr (pow_nonneg hr 3)
    have hC : 0 ≤ A * R ^ k := by positivity
    have h4 : (ε * r) * r ^ 3 = ε * r ^ 4 := by ring
    linarith

lemma re_pearceyPhase_ray_bound {e : ℂ} (he4 : I * e ^ 4 = -1) (hen : ‖e‖ = 1)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a T Z : ℂ, ‖a‖ ≤ M → ‖T‖ ≤ M → ‖Z‖ ≤ M →
      ∀ r : ℝ, 0 ≤ r → (pearceyPhase T Z (a + (r : ℂ) * e)).re ≤ -(r ^ 4 / 2) + C := by
  obtain ⟨C1, hC1, hb1'⟩ := coeff_pow_le_quartic 1 (by omega)
    (show (0 : ℝ) ≤ 4 * M ^ 3 + 2 * M ^ 2 + M by positivity) (show (0 : ℝ) < 1 / 6 by norm_num)
  obtain ⟨C2, hC2, hb2'⟩ := coeff_pow_le_quartic 2 (by omega)
    (show (0 : ℝ) ≤ 6 * M ^ 2 + M by positivity) (show (0 : ℝ) < 1 / 6 by norm_num)
  obtain ⟨C3, hC3, hb3'⟩ := coeff_pow_le_quartic 3 (by omega)
    (show (0 : ℝ) ≤ 4 * M by positivity) (show (0 : ℝ) < 1 / 6 by norm_num)
  refine ⟨(M ^ 4 + M ^ 3 + M ^ 2) + C1 + C2 + C3, by positivity, fun a T Z ha hT hZ r hr => ?_⟩
  have hre : (pearceyPhase T Z (a + (r : ℂ) * e)).re =
      -(r ^ 4) + (I * (a ^ 4 - T * a ^ 2 - Z * a) +
        I * (4 * a ^ 3 * e - 2 * T * a * e - Z * e) * (r : ℂ) +
        I * (6 * a ^ 2 * e ^ 2 - T * e ^ 2) * (r : ℂ) ^ 2 +
        I * (4 * a * e ^ 3) * (r : ℂ) ^ 3).re := by
    have hsplit : pearceyPhase T Z (a + (r : ℂ) * e) =
        -((r : ℂ) ^ 4) + (I * (a ^ 4 - T * a ^ 2 - Z * a) +
          I * (4 * a ^ 3 * e - 2 * T * a * e - Z * e) * (r : ℂ) +
          I * (6 * a ^ 2 * e ^ 2 - T * e ^ 2) * (r : ℂ) ^ 2 +
          I * (4 * a * e ^ 3) * (r : ℂ) ^ 3) := by
      unfold pearceyPhase
      have h4 : I * ((r : ℂ) * e) ^ 4 = -((r : ℂ) ^ 4) := by
        calc
          I * ((r : ℂ) * e) ^ 4 = (r : ℂ) ^ 4 * (I * e ^ 4) := by ring
          _ = (r : ℂ) ^ 4 * (-1) := by rw [he4]
          _ = -((r : ℂ) ^ 4) := by ring
      linear_combination h4
    rw [hsplit, add_re, neg_re]
    norm_cast
  have hb0 : ‖I * (a ^ 4 - T * a ^ 2 - Z * a)‖ ≤ M ^ 4 + M ^ 3 + M ^ 2 := by
    rw [norm_mul, norm_I, one_mul]
    calc
      ‖a ^ 4 - T * a ^ 2 - Z * a‖ ≤ ‖a ^ 4 - T * a ^ 2‖ + ‖Z * a‖ := norm_sub_le _ _
      _ ≤ ‖a ^ 4‖ + ‖T * a ^ 2‖ + ‖Z * a‖ := by linarith [norm_sub_le (a ^ 4) (T * a ^ 2)]
      _ = ‖a‖ ^ 4 + ‖T‖ * ‖a‖ ^ 2 + ‖Z‖ * ‖a‖ := by simp [norm_pow]
      _ ≤ M ^ 4 + M * M ^ 2 + M * M := by gcongr
      _ = M ^ 4 + M ^ 3 + M ^ 2 := by ring
  have hb1 : ‖I * (4 * a ^ 3 * e - 2 * T * a * e - Z * e)‖ ≤ 4 * M ^ 3 + 2 * M ^ 2 + M := by
    rw [norm_mul, norm_I, one_mul]
    calc
      ‖4 * a ^ 3 * e - 2 * T * a * e - Z * e‖ ≤ ‖4 * a ^ 3 * e - 2 * T * a * e‖ + ‖Z * e‖ :=
        norm_sub_le _ _
      _ ≤ ‖4 * a ^ 3 * e‖ + ‖2 * T * a * e‖ + ‖Z * e‖ := by
        linarith [norm_sub_le (4 * a ^ 3 * e) (2 * T * a * e)]
      _ = 4 * ‖a‖ ^ 3 * ‖e‖ + 2 * ‖T‖ * ‖a‖ * ‖e‖ + ‖Z‖ * ‖e‖ := by
        simp [norm_pow]
      _ = 4 * ‖a‖ ^ 3 + 2 * ‖T‖ * ‖a‖ + ‖Z‖ := by rw [hen]; ring
      _ ≤ 4 * M ^ 3 + 2 * M * M + M := by gcongr
      _ = 4 * M ^ 3 + 2 * M ^ 2 + M := by ring
  have hb2 : ‖I * (6 * a ^ 2 * e ^ 2 - T * e ^ 2)‖ ≤ 6 * M ^ 2 + M := by
    rw [norm_mul, norm_I, one_mul]
    calc
      ‖6 * a ^ 2 * e ^ 2 - T * e ^ 2‖ ≤ ‖6 * a ^ 2 * e ^ 2‖ + ‖T * e ^ 2‖ := norm_sub_le _ _
      _ = 6 * ‖a‖ ^ 2 * ‖e‖ ^ 2 + ‖T‖ * ‖e‖ ^ 2 := by simp [norm_pow]
      _ = 6 * ‖a‖ ^ 2 + ‖T‖ := by rw [hen]; ring
      _ ≤ 6 * M ^ 2 + M := by gcongr
  have hb3 : ‖I * (4 * a * e ^ 3)‖ ≤ 4 * M := by
    rw [norm_mul, norm_I, one_mul]
    calc
      ‖4 * a * e ^ 3‖ = 4 * ‖a‖ * ‖e‖ ^ 3 := by simp [norm_pow]
      _ = 4 * ‖a‖ := by rw [hen]; ring
      _ ≤ 4 * M := by gcongr
  have hnorm : (I * (a ^ 4 - T * a ^ 2 - Z * a) +
      I * (4 * a ^ 3 * e - 2 * T * a * e - Z * e) * (r : ℂ) +
      I * (6 * a ^ 2 * e ^ 2 - T * e ^ 2) * (r : ℂ) ^ 2 +
      I * (4 * a * e ^ 3) * (r : ℂ) ^ 3).re ≤
      (M ^ 4 + M ^ 3 + M ^ 2) + (4 * M ^ 3 + 2 * M ^ 2 + M) * r +
        (6 * M ^ 2 + M) * r ^ 2 + (4 * M) * r ^ 3 := by
    refine le_trans (Complex.re_le_norm _) ?_
    calc
      ‖I * (a ^ 4 - T * a ^ 2 - Z * a) +
          I * (4 * a ^ 3 * e - 2 * T * a * e - Z * e) * (r : ℂ) +
          I * (6 * a ^ 2 * e ^ 2 - T * e ^ 2) * (r : ℂ) ^ 2 +
          I * (4 * a * e ^ 3) * (r : ℂ) ^ 3‖
        ≤ ‖I * (a ^ 4 - T * a ^ 2 - Z * a) +
            I * (4 * a ^ 3 * e - 2 * T * a * e - Z * e) * (r : ℂ) +
            I * (6 * a ^ 2 * e ^ 2 - T * e ^ 2) * (r : ℂ) ^ 2‖ +
            ‖I * (4 * a * e ^ 3) * (r : ℂ) ^ 3‖ := norm_add_le _ _
      _ ≤ ‖I * (a ^ 4 - T * a ^ 2 - Z * a) +
            I * (4 * a ^ 3 * e - 2 * T * a * e - Z * e) * (r : ℂ)‖ +
            ‖I * (6 * a ^ 2 * e ^ 2 - T * e ^ 2) * (r : ℂ) ^ 2‖ +
            ‖I * (4 * a * e ^ 3) * (r : ℂ) ^ 3‖ := by
        linarith [norm_add_le (I * (a ^ 4 - T * a ^ 2 - Z * a) +
          I * (4 * a ^ 3 * e - 2 * T * a * e - Z * e) * (r : ℂ))
          (I * (6 * a ^ 2 * e ^ 2 - T * e ^ 2) * (r : ℂ) ^ 2)]
      _ ≤ ‖I * (a ^ 4 - T * a ^ 2 - Z * a)‖ +
            ‖I * (4 * a ^ 3 * e - 2 * T * a * e - Z * e) * (r : ℂ)‖ +
            ‖I * (6 * a ^ 2 * e ^ 2 - T * e ^ 2) * (r : ℂ) ^ 2‖ +
            ‖I * (4 * a * e ^ 3) * (r : ℂ) ^ 3‖ := by
        linarith [norm_add_le (I * (a ^ 4 - T * a ^ 2 - Z * a))
          (I * (4 * a ^ 3 * e - 2 * T * a * e - Z * e) * (r : ℂ))]
      _ = ‖I * (a ^ 4 - T * a ^ 2 - Z * a)‖ +
            ‖I * (4 * a ^ 3 * e - 2 * T * a * e - Z * e)‖ * r +
            ‖I * (6 * a ^ 2 * e ^ 2 - T * e ^ 2)‖ * r ^ 2 +
            ‖I * (4 * a * e ^ 3)‖ * r ^ 3 := by
        simp [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr]
      _ ≤ (M ^ 4 + M ^ 3 + M ^ 2) + (4 * M ^ 3 + 2 * M ^ 2 + M) * r +
            (6 * M ^ 2 + M) * r ^ 2 + (4 * M) * r ^ 3 := by gcongr
  have hq1 := hb1' r hr
  have hq2 := hb2' r hr
  have hq3 := hb3' r hr
  simp only [pow_one] at hq1
  linarith

lemma pow_add_mul_exp_neg_quartic_le (k : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 ≤ r →
      (M + r) ^ k * Real.exp (-(r ^ 4 / 2)) ≤ K * Real.exp (-r) := by
  refine ⟨(k.factorial : ℝ) * Real.exp (M + 4), by positivity, fun r hr => ?_⟩
  have hfac : (M + r) ^ k / (k.factorial : ℝ) ≤ Real.exp (M + r) :=
    Real.pow_div_factorial_le_exp (M + r) (by linarith) k
  have hpow : (M + r) ^ k ≤ (k.factorial : ℝ) * Real.exp (M + r) := by
    have hf : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    exact (div_le_iff₀ hf).mp hfac |>.trans (by rw [mul_comm])
  have hquart : 2 * r - 4 ≤ r ^ 4 / 2 := by
    rcases le_or_gt r 2 with h | h
    · have : 0 ≤ r ^ 4 / 2 := by positivity
      linarith
    · have hr2 : 4 < r ^ 2 := by nlinarith
      have h1 : 4 ≤ r ^ 3 / 2 := by nlinarith
      nlinarith
  have hexp : Real.exp (M + r) * Real.exp (-(r ^ 4 / 2)) ≤ Real.exp (M + 4) * Real.exp (-r) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    (M + r) ^ k * Real.exp (-(r ^ 4 / 2))
      ≤ ((k.factorial : ℝ) * Real.exp (M + r)) * Real.exp (-(r ^ 4 / 2)) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (k.factorial : ℝ) * (Real.exp (M + r) * Real.exp (-(r ^ 4 / 2))) := by ring
    _ ≤ (k.factorial : ℝ) * (Real.exp (M + 4) * Real.exp (-r)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (k.factorial : ℝ) * Real.exp (M + 4) * Real.exp (-r) := by ring

lemma norm_pearceyIntegrand_bound (k : ℕ) {e : ℂ} (he4 : I * e ^ 4 = -1) (hen : ‖e‖ = 1)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a T Z : ℂ, ‖a‖ ≤ M → ‖T‖ ≤ M → ‖Z‖ ≤ M →
      ∀ r : ℝ, 0 ≤ r → ‖pearceyIntegrand k a e T Z r‖ ≤ C * Real.exp (-r) := by
  obtain ⟨C0, hC0, hre⟩ := re_pearceyPhase_ray_bound he4 hen hM
  obtain ⟨K, hK, hpow⟩ := pow_add_mul_exp_neg_quartic_le k hM
  refine ⟨K * Real.exp C0, by positivity, fun a T Z ha hT hZ r hr => ?_⟩
  unfold pearceyIntegrand
  rw [norm_mul, norm_mul, hen, one_mul, norm_pow, norm_mul, norm_neg, norm_I, one_mul,
    Complex.norm_exp]
  have hzeta : ‖a + (r : ℂ) * e‖ ≤ M + r := by
    calc
      ‖a + (r : ℂ) * e‖ ≤ ‖a‖ + ‖(r : ℂ) * e‖ := norm_add_le _ _
      _ = ‖a‖ + r := by simp [hen, Complex.norm_real, Real.norm_of_nonneg hr]
      _ ≤ M + r := by linarith
  have h1 : ‖a + (r : ℂ) * e‖ ^ k ≤ (M + r) ^ k :=
    pow_le_pow_left₀ (norm_nonneg _) hzeta k
  have h2 : Real.exp (pearceyPhase T Z (a + (r : ℂ) * e)).re ≤
      Real.exp (-(r ^ 4 / 2)) * Real.exp C0 := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (hre a T Z ha hT hZ r hr)
  calc
    ‖a + (r : ℂ) * e‖ ^ k * Real.exp (pearceyPhase T Z (a + (r : ℂ) * e)).re
      ≤ (M + r) ^ k * (Real.exp (-(r ^ 4 / 2)) * Real.exp C0) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (pow_nonneg (by linarith) k)
    _ = ((M + r) ^ k * Real.exp (-(r ^ 4 / 2))) * Real.exp C0 := by ring
    _ ≤ (K * Real.exp (-r)) * Real.exp C0 :=
        mul_le_mul_of_nonneg_right (hpow r hr) (Real.exp_pos _).le
    _ = K * Real.exp C0 * Real.exp (-r) := by ring

lemma continuous_pearceyIntegrand (k : ℕ) (a e T Z : ℂ) :
    Continuous (pearceyIntegrand k a e T Z) := by
  unfold pearceyIntegrand pearceyPhase
  fun_prop

lemma integrableOn_pearceyIntegrand (k : ℕ) {e : ℂ} (he4 : I * e ^ 4 = -1) (hen : ‖e‖ = 1)
    (a T Z : ℂ) :
    IntegrableOn (pearceyIntegrand k a e T Z) (Ioi (0 : ℝ)) := by
  set M : ℝ := max (max ‖a‖ ‖T‖) ‖Z‖
  have hM : 0 ≤ M := le_trans (norm_nonneg Z) (le_max_right _ _)
  obtain ⟨C, _, hbound⟩ := norm_pearceyIntegrand_bound k he4 hen hM
  have hint : IntegrableOn (fun r : ℝ => C * Real.exp (-r)) (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun r : ℝ => Real.exp ((-1 : ℝ) * r)) (Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_Ioi (by norm_num) 0
    have h2 : IntegrableOn (fun r : ℝ => C * Real.exp ((-1 : ℝ) * r)) (Ioi (0 : ℝ)) :=
      h1.const_mul C
    simpa only [neg_mul, one_mul] using h2
  refine hint.mono' (continuous_pearceyIntegrand k a e T Z).aestronglyMeasurable ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
  exact hbound a T Z (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _) r hr.le

lemma tendsto_pearceyIntegrand_zero (k : ℕ) {e : ℂ} (he4 : I * e ^ 4 = -1) (hen : ‖e‖ = 1)
    (a T Z : ℂ) :
    Tendsto (pearceyIntegrand k a e T Z) atTop (nhds 0) := by
  set M : ℝ := max (max ‖a‖ ‖T‖) ‖Z‖
  have hM : 0 ≤ M := le_trans (norm_nonneg Z) (le_max_right _ _)
  obtain ⟨C, _, hbound⟩ := norm_pearceyIntegrand_bound k he4 hen hM
  refine squeeze_zero_norm' ?_ (by simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  exact hbound a T Z (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _) r hr

lemma hasDerivAt_pearceyRayMoment_Z (k : ℕ) {e : ℂ} (he4 : I * e ^ 4 = -1) (hen : ‖e‖ = 1)
    (a T Z : ℂ) :
    HasDerivAt (fun z => pearceyRayMoment k a e T z) (pearceyRayMoment (k + 1) a e T Z) Z := by
  set M : ℝ := max (max ‖a‖ ‖T‖) (‖Z‖ + 1)
  have hM : 0 ≤ M := le_trans (by positivity) (le_max_right _ _)
  obtain ⟨C, _, hbound⟩ := norm_pearceyIntegrand_bound (k + 1) he4 hen hM
  have hint_bound : Integrable (fun r : ℝ => C * Real.exp (-r))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have h1 : IntegrableOn (fun r : ℝ => Real.exp ((-1 : ℝ) * r)) (Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_Ioi (by norm_num) 0
    simpa [neg_mul, one_mul] using h1.const_mul C
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball Z 1) (F := fun z r => pearceyIntegrand k a e T z r)
    (F' := fun z r => pearceyIntegrand (k + 1) a e T z r)
    (bound := fun r => C * Real.exp (-r))
    (Metric.ball_mem_nhds Z zero_lt_one) ?_ ?_ ?_ ?_ hint_bound ?_).2
  · exact Eventually.of_forall fun z =>
      (continuous_pearceyIntegrand k a e T z).aestronglyMeasurable
  · exact integrableOn_pearceyIntegrand k he4 hen a T Z
  · exact (continuous_pearceyIntegrand (k + 1) a e T Z).aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr z hz
    have hzM : ‖z‖ ≤ M := by
      have h1 : ‖z‖ ≤ ‖Z‖ + 1 := by
        have hdist : ‖z - Z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        calc
          ‖z‖ = ‖(z - Z) + Z‖ := by ring_nf
          _ ≤ ‖z - Z‖ + ‖Z‖ := norm_add_le _ _
          _ ≤ 1 + ‖Z‖ := by linarith
          _ = ‖Z‖ + 1 := by ring
      exact le_trans h1 (le_max_right _ _)
    exact hbound a T z (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) (le_max_left _ _)) hzM r hr.le
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r _ z _
    unfold pearceyIntegrand pearceyPhase
    set ζ : ℂ := a + (r : ℂ) * e
    have hph : HasDerivAt (fun w : ℂ => I * (ζ ^ 4 - T * ζ ^ 2 - w * ζ)) (-I * ζ) z := by
      have h1 : HasDerivAt (fun w : ℂ => w * ζ) ζ z := by
        simpa using (hasDerivAt_id z).mul_const ζ
      have h2 : HasDerivAt (fun w : ℂ => ζ ^ 4 - T * ζ ^ 2 - w * ζ) (-ζ) z := by
        simpa using (hasDerivAt_const z (ζ ^ 4 - T * ζ ^ 2)).fun_sub h1
      simpa [mul_neg, neg_mul] using h2.const_mul I
    have hexp := hph.cexp
    have hmul := hexp.const_mul (e * (-I * ζ) ^ k)
    convert hmul using 1
    rw [pow_succ]
    ring

lemma hasDerivAt_pearceyMoment_Z (k : ℕ) (a T Z : ℂ) :
    HasDerivAt (fun z => pearceyMoment k a T z) (pearceyMoment (k + 1) a T Z) Z := by
  unfold pearceyMoment
  exact (hasDerivAt_pearceyRayMoment_Z k mul_rayDir₁_pow_four norm_rayDir₁ a T Z).fun_neg.fun_add
    (hasDerivAt_pearceyRayMoment_Z k mul_rayDir₂_pow_four norm_rayDir₂ a T Z)

lemma hasDerivAt_pearceyRayMoment_T (k : ℕ) {e : ℂ} (he4 : I * e ^ 4 = -1) (hen : ‖e‖ = 1)
    (a T Z : ℂ) :
    HasDerivAt (fun t => pearceyRayMoment k a e t Z) (I * pearceyRayMoment (k + 2) a e T Z) T := by
  set M : ℝ := max (max ‖a‖ (‖T‖ + 1)) ‖Z‖
  have hM : 0 ≤ M := le_trans (norm_nonneg Z) (le_max_right _ _)
  obtain ⟨C, _, hbound⟩ := norm_pearceyIntegrand_bound (k + 2) he4 hen hM
  have hint_bound : Integrable (fun r : ℝ => C * Real.exp (-r))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have h1 : IntegrableOn (fun r : ℝ => Real.exp ((-1 : ℝ) * r)) (Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_Ioi (by norm_num) 0
    simpa [neg_mul, one_mul] using h1.const_mul C
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball T 1) (F := fun t r => pearceyIntegrand k a e t Z r)
    (F' := fun t r => I * pearceyIntegrand (k + 2) a e t Z r)
    (bound := fun r => C * Real.exp (-r))
    (Metric.ball_mem_nhds T zero_lt_one) ?_ ?_ ?_ ?_ hint_bound ?_).2
  · simpa [pearceyRayMoment, integral_const_mul] using hres
  · exact Eventually.of_forall fun t =>
      (continuous_pearceyIntegrand k a e t Z).aestronglyMeasurable
  · exact integrableOn_pearceyIntegrand k he4 hen a T Z
  · exact ((continuous_pearceyIntegrand (k + 2) a e T Z).const_mul I).aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr t ht
    rw [norm_mul, norm_I, one_mul]
    have htM : ‖t‖ ≤ M := by
      have h1 : ‖t‖ ≤ ‖T‖ + 1 := by
        have hdist : ‖t - T‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using ht
        calc
          ‖t‖ = ‖(t - T) + T‖ := by ring_nf
          _ ≤ ‖t - T‖ + ‖T‖ := norm_add_le _ _
          _ ≤ 1 + ‖T‖ := by linarith
          _ = ‖T‖ + 1 := by ring
      exact le_trans h1 (le_trans (le_max_right _ _) (le_max_left _ _))
    exact hbound a t Z (le_trans (le_max_left _ _) (le_max_left _ _)) htM (le_max_right _ _) r hr.le
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r _ t _
    unfold pearceyIntegrand pearceyPhase
    set ζ : ℂ := a + (r : ℂ) * e
    have hph : HasDerivAt (fun w : ℂ => I * (ζ ^ 4 - w * ζ ^ 2 - Z * ζ)) (-I * ζ ^ 2) t := by
      have h1 : HasDerivAt (fun w : ℂ => w * ζ ^ 2) (ζ ^ 2) t := by
        simpa using (hasDerivAt_id t).mul_const (ζ ^ 2)
      have h2 : HasDerivAt (fun w : ℂ => ζ ^ 4 - w * ζ ^ 2 - Z * ζ) (-(ζ ^ 2)) t := by
        have := ((hasDerivAt_const t (ζ ^ 4)).fun_sub h1).sub_const (Z * ζ)
        simpa using this
      simpa [mul_neg, neg_mul] using h2.const_mul I
    have hexp := hph.cexp
    have hmul := hexp.const_mul (e * (-I * ζ) ^ k)
    convert hmul using 1
    have hi2 : (-I * ζ) ^ 2 = -(ζ ^ 2) := by
      rw [mul_pow, neg_sq, I_sq]
      ring
    rw [pow_add, hi2]
    ring

lemma hasDerivAt_pearceyMoment_T (k : ℕ) (a T Z : ℂ) :
    HasDerivAt (fun t => pearceyMoment k a t Z) (I * pearceyMoment (k + 2) a T Z) T := by
  unfold pearceyMoment
  have h1 := (hasDerivAt_pearceyRayMoment_T k mul_rayDir₁_pow_four norm_rayDir₁ a T Z).fun_neg
  have h2 := hasDerivAt_pearceyRayMoment_T k mul_rayDir₂_pow_four norm_rayDir₂ a T Z
  convert h1.fun_add h2 using 1
  ring

lemma deriv_pearceyMoment_Z (k : ℕ) (a T Z : ℂ) :
    deriv (fun z => pearceyMoment k a T z) Z = pearceyMoment (k + 1) a T Z :=
  (hasDerivAt_pearceyMoment_Z k a T Z).deriv

lemma differentiable_pearceyMoment_Z (k : ℕ) (a T : ℂ) :
    Differentiable ℂ (fun z => pearceyMoment k a T z) :=
  fun z => (hasDerivAt_pearceyMoment_Z k a T z).differentiableAt

lemma differentiable_pearceyTau (T : ℂ) : Differentiable ℂ (pearceyTau T) :=
  differentiable_pearceyMoment_Z 0 0 T

lemma deriv_pearceyTau (T Z : ℂ) : deriv (pearceyTau T) Z = pearceyMoment 1 0 T Z :=
  deriv_pearceyMoment_Z 0 0 T Z

lemma deriv2_pearceyTau (T Z : ℂ) :
    deriv (deriv (pearceyTau T)) Z = pearceyMoment 2 0 T Z := by
  have h : deriv (pearceyTau T) = fun z => pearceyMoment 1 0 T z :=
    funext (deriv_pearceyTau T)
  rw [h]
  exact deriv_pearceyMoment_Z 1 0 T Z

lemma deriv3_pearceyTau (T Z : ℂ) :
    deriv (deriv (deriv (pearceyTau T))) Z = pearceyMoment 3 0 T Z := by
  have h : deriv (deriv (pearceyTau T)) = fun z => pearceyMoment 2 0 T z :=
    funext (deriv2_pearceyTau T)
  rw [h]
  exact deriv_pearceyMoment_Z 2 0 T Z

lemma hasDerivAt_pearceyTau_T (T Z : ℂ) :
    HasDerivAt (fun t => pearceyTau t Z) (I * deriv (deriv (pearceyTau T)) Z) T := by
  rw [deriv2_pearceyTau]
  exact hasDerivAt_pearceyMoment_T 0 0 T Z

private lemma hasDerivAt_pearceyPhase_affine (T Z a b : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => pearceyPhase T Z (a + (t : ℂ) * b))
      (I * (4 * (a + (x : ℂ) * b) ^ 3 - 2 * T * (a + (x : ℂ) * b) - Z) * b) x := by
  set ζ : ℂ := a + (x : ℂ) * b
  have hζ : HasDerivAt (fun t : ℝ => a + (t : ℂ) * b) b x := by
    simpa using (hasDerivAt_const x a).fun_add ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const b)
  have h4 : HasDerivAt (fun t : ℝ => (a + (t : ℂ) * b) ^ 4) (4 * ζ ^ 3 * b) x := by
    simpa [Nat.cast_ofNat] using hζ.fun_pow 4
  have h2 : HasDerivAt (fun t : ℝ => T * (a + (t : ℂ) * b) ^ 2) (T * (2 * ζ ^ 1 * b)) x := by
    simpa [Nat.cast_ofNat] using (hζ.fun_pow 2).const_mul T
  have h1 : HasDerivAt (fun t : ℝ => Z * (a + (t : ℂ) * b)) (Z * b) x := hζ.const_mul Z
  have hsub := (h4.fun_sub h2).fun_sub h1
  unfold pearceyPhase
  convert hsub.const_mul I using 1
  ring

private lemma ray_ode_eq_neg_one {e : ℂ} (he4 : I * e ^ 4 = -1) (hen : ‖e‖ = 1) (T Z : ℂ) :
    4 * pearceyRayMoment 3 0 e T Z + 2 * T * pearceyRayMoment 1 0 e T Z -
      I * Z * pearceyRayMoment 0 0 e T Z = -1 := by
  let f : ℝ → ℂ := fun r => exp (pearceyPhase T Z ((r : ℂ) * e))
  let f' : ℝ → ℂ := fun r =>
    4 * pearceyIntegrand 3 0 e T Z r + 2 * T * pearceyIntegrand 1 0 e T Z r -
      I * Z * pearceyIntegrand 0 0 e T Z r
  have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt f (f' r) r := by
    intro r _
    have hph := hasDerivAt_pearceyPhase_affine T Z 0 e r
    simp only [zero_add] at hph
    have hexp := hph.cexp
    convert hexp using 1
    simp only [f', pearceyIntegrand, zero_add, pow_zero, pow_one]
    have hI3 : (-I * ((r : ℂ) * e)) ^ 3 = I * ((r : ℂ) * e) ^ 3 := by
      rw [mul_pow]
      have : (-I) ^ 3 = I := by
        calc
          (-I) ^ 3 = -(I ^ 2 * I) := by ring
          _ = -(-1 * I) := by rw [I_sq]
          _ = I := by ring
      rw [this]
    rw [hI3]
    ring
  have hf'int : IntegrableOn f' (Ioi (0 : ℝ)) := by
    have h3 := (integrableOn_pearceyIntegrand 3 he4 hen 0 T Z).const_mul 4
    have h1 := (integrableOn_pearceyIntegrand 1 he4 hen 0 T Z).const_mul (2 * T)
    have h0 := (integrableOn_pearceyIntegrand 0 he4 hen 0 T Z).const_mul (I * Z)
    exact (h3.add h1).sub h0
  have hlim : Tendsto f atTop (nhds 0) := by
    have h0 := tendsto_pearceyIntegrand_zero 0 he4 hen 0 T Z
    have he0 : e ≠ 0 := by
      intro h
      rw [h, norm_zero] at hen
      norm_num at hen
    have hdiv := h0.const_mul e⁻¹
    simp only [mul_zero] at hdiv
    refine hdiv.congr fun r => ?_
    simp [f, pearceyIntegrand, ← mul_assoc, inv_mul_cancel₀ he0]
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf'int hlim
  have hf0 : f 0 = 1 := by simp [f, pearceyPhase]
  rw [hf0, zero_sub] at hint
  have h3 := (integrableOn_pearceyIntegrand 3 he4 hen 0 T Z).const_mul 4
  have h1 := (integrableOn_pearceyIntegrand 1 he4 hen 0 T Z).const_mul (2 * T)
  have h0 := (integrableOn_pearceyIntegrand 0 he4 hen 0 T Z).const_mul (I * Z)
  have hlin : ∫ r in Ioi (0 : ℝ), f' r =
      4 * pearceyRayMoment 3 0 e T Z + 2 * T * pearceyRayMoment 1 0 e T Z -
        I * Z * pearceyRayMoment 0 0 e T Z := by
    have hsub := integral_sub (μ := volume.restrict (Ioi (0 : ℝ))) (h3.add h1) h0
    have hadd := integral_add (μ := volume.restrict (Ioi (0 : ℝ))) h3 h1
    simp only [f', pearceyRayMoment, Pi.add_apply] at hsub hadd ⊢
    rw [hsub, hadd, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [← hlin]
  exact hint

theorem pearceyTau_ode (T Z : ℂ) :
    4 * deriv (deriv (deriv (pearceyTau T))) Z + 2 * T * deriv (pearceyTau T) Z -
      I * Z * pearceyTau T Z = 0 := by
  rw [deriv3_pearceyTau, deriv_pearceyTau, pearceyTau]
  unfold pearceyMoment
  have h1 := ray_ode_eq_neg_one mul_rayDir₁_pow_four norm_rayDir₁ T Z
  have h2 := ray_ode_eq_neg_one mul_rayDir₂_pow_four norm_rayDir₂ T Z
  linear_combination -h1 + h2

private lemma hasDerivAt_pearceyRayMoment_shift {e : ℂ} (he4 : I * e ^ 4 = -1) (hen : ‖e‖ = 1)
    (a T Z : ℂ) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => pearceyRayMoment 0 ((s : ℂ) * a) e T Z)
      (-a * exp (pearceyPhase T Z ((s₀ : ℂ) * a))) s₀ := by
  set M : ℝ := max (max ((|s₀| + 1) * ‖a‖) ‖T‖) ‖Z‖
  have hM : 0 ≤ M := le_trans (norm_nonneg Z) (le_max_right _ _)
  obtain ⟨C3, _, hb3⟩ := norm_pearceyIntegrand_bound 3 he4 hen hM
  obtain ⟨C1, _, hb1⟩ := norm_pearceyIntegrand_bound 1 he4 hen hM
  obtain ⟨C0, _, hb0⟩ := norm_pearceyIntegrand_bound 0 he4 hen hM
  let F : ℝ → ℝ → ℂ := fun s r => pearceyIntegrand 0 ((s : ℂ) * a) e T Z r
  let F' : ℝ → ℝ → ℂ := fun s r =>
    a * (4 * pearceyIntegrand 3 ((s : ℂ) * a) e T Z r +
      2 * T * pearceyIntegrand 1 ((s : ℂ) * a) e T Z r -
      I * Z * pearceyIntegrand 0 ((s : ℂ) * a) e T Z r)
  set C : ℝ := ‖a‖ * (4 * C3 + 2 * ‖T‖ * C1 + ‖Z‖ * C0)
  have hint_bound : Integrable (fun r : ℝ => C * Real.exp (-r))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have h1 : IntegrableOn (fun r : ℝ => Real.exp ((-1 : ℝ) * r)) (Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_Ioi (by norm_num) 0
    simpa [neg_mul, one_mul] using h1.const_mul C
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball s₀ 1) (F := F) (F' := F') (bound := fun r => C * Real.exp (-r))
    (Metric.ball_mem_nhds s₀ zero_lt_one) ?_ ?_ ?_ ?_ hint_bound ?_).2
  · let g : ℝ → ℂ := fun r => exp (pearceyPhase T Z ((s₀ : ℂ) * a + (r : ℂ) * e))
    have hgderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt g
        (4 * pearceyIntegrand 3 ((s₀ : ℂ) * a) e T Z r +
          2 * T * pearceyIntegrand 1 ((s₀ : ℂ) * a) e T Z r -
          I * Z * pearceyIntegrand 0 ((s₀ : ℂ) * a) e T Z r) r := by
      intro r _
      set ζ : ℂ := (s₀ : ℂ) * a + (r : ℂ) * e
      have hph := hasDerivAt_pearceyPhase_affine T Z ((s₀ : ℂ) * a) e r
      convert hph.cexp using 1
      simp only [pearceyIntegrand, pow_zero, pow_one]
      have hI3 : (-I * ζ) ^ 3 = I * ζ ^ 3 := by
        rw [mul_pow]
        have : (-I) ^ 3 = I := by
          calc
            (-I) ^ 3 = -(I ^ 2 * I) := by ring
            _ = -(-1 * I) := by rw [I_sq]
            _ = I := by ring
        rw [this]
      rw [hI3]
      ring
    have hgint : IntegrableOn (fun r =>
        4 * pearceyIntegrand 3 ((s₀ : ℂ) * a) e T Z r +
          2 * T * pearceyIntegrand 1 ((s₀ : ℂ) * a) e T Z r -
          I * Z * pearceyIntegrand 0 ((s₀ : ℂ) * a) e T Z r) (Ioi (0 : ℝ)) := by
      have h3 := (integrableOn_pearceyIntegrand 3 he4 hen ((s₀ : ℂ) * a) T Z).const_mul 4
      have h1 := (integrableOn_pearceyIntegrand 1 he4 hen ((s₀ : ℂ) * a) T Z).const_mul (2 * T)
      have h0 := (integrableOn_pearceyIntegrand 0 he4 hen ((s₀ : ℂ) * a) T Z).const_mul (I * Z)
      exact (h3.add h1).sub h0
    have hglim : Tendsto g atTop (nhds 0) := by
      have h0 := tendsto_pearceyIntegrand_zero 0 he4 hen ((s₀ : ℂ) * a) T Z
      have he0 : e ≠ 0 := by
        intro h
        rw [h, norm_zero] at hen
        norm_num at hen
      have hdiv := h0.const_mul e⁻¹
      simp only [mul_zero] at hdiv
      refine hdiv.congr fun r => ?_
      simp [g, pearceyIntegrand, ← mul_assoc, inv_mul_cancel₀ he0]
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hgderiv hgint hglim
    have hval : ∫ r in Ioi (0 : ℝ), F' s₀ r = -a * exp (pearceyPhase T Z ((s₀ : ℂ) * a)) := by
      simp only [F', integral_const_mul]
      rw [hftc]
      simp [g]
    rw [hval] at hmain
    exact hmain
  · exact Eventually.of_forall fun s =>
      (continuous_pearceyIntegrand 0 ((s : ℂ) * a) e T Z).aestronglyMeasurable
  · exact integrableOn_pearceyIntegrand 0 he4 hen ((s₀ : ℂ) * a) T Z
  · have hc : Continuous (F' s₀) := by
      have hc3 := (continuous_pearceyIntegrand 3 ((s₀ : ℂ) * a) e T Z).const_mul 4
      have hc1 := (continuous_pearceyIntegrand 1 ((s₀ : ℂ) * a) e T Z).const_mul (2 * T)
      have hc0 := (continuous_pearceyIntegrand 0 ((s₀ : ℂ) * a) e T Z).const_mul (I * Z)
      exact ((hc3.add hc1).sub hc0).const_mul a
    exact hc.aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr s hs
    have hsa : ‖(s : ℂ) * a‖ ≤ M := by
      have hs1 : |s| ≤ |s₀| + 1 := by
        have hdist : |s - s₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
        calc
          |s| = |(s - s₀) + s₀| := by ring_nf
          _ ≤ |s - s₀| + |s₀| := abs_add_le _ _
          _ ≤ 1 + |s₀| := by linarith
          _ = |s₀| + 1 := by ring
      have hmul : ‖(s : ℂ) * a‖ ≤ (|s₀| + 1) * ‖a‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hs1 (norm_nonneg a)
      exact le_trans hmul (le_trans (le_max_left _ _) (le_max_left _ _))
    have hT : ‖T‖ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have hZ : ‖Z‖ ≤ M := le_max_right _ _
    have h3 := hb3 ((s : ℂ) * a) T Z hsa hT hZ r hr.le
    have h1 := hb1 ((s : ℂ) * a) T Z hsa hT hZ r hr.le
    have h0 := hb0 ((s : ℂ) * a) T Z hsa hT hZ r hr.le
    simp only [F', norm_mul]
    have hsum : ‖4 * pearceyIntegrand 3 ((s : ℂ) * a) e T Z r +
        2 * T * pearceyIntegrand 1 ((s : ℂ) * a) e T Z r -
        I * Z * pearceyIntegrand 0 ((s : ℂ) * a) e T Z r‖ ≤
        (4 * C3 + 2 * ‖T‖ * C1 + ‖Z‖ * C0) * Real.exp (-r) := by
      calc
        ‖4 * pearceyIntegrand 3 ((s : ℂ) * a) e T Z r +
            2 * T * pearceyIntegrand 1 ((s : ℂ) * a) e T Z r -
            I * Z * pearceyIntegrand 0 ((s : ℂ) * a) e T Z r‖
          ≤ ‖4 * pearceyIntegrand 3 ((s : ℂ) * a) e T Z r +
              2 * T * pearceyIntegrand 1 ((s : ℂ) * a) e T Z r‖ +
              ‖I * Z * pearceyIntegrand 0 ((s : ℂ) * a) e T Z r‖ := norm_sub_le _ _
        _ ≤ ‖4 * pearceyIntegrand 3 ((s : ℂ) * a) e T Z r‖ +
              ‖2 * T * pearceyIntegrand 1 ((s : ℂ) * a) e T Z r‖ +
              ‖I * Z * pearceyIntegrand 0 ((s : ℂ) * a) e T Z r‖ := by
          linarith [norm_add_le (4 * pearceyIntegrand 3 ((s : ℂ) * a) e T Z r)
            (2 * T * pearceyIntegrand 1 ((s : ℂ) * a) e T Z r)]
        _ = 4 * ‖pearceyIntegrand 3 ((s : ℂ) * a) e T Z r‖ +
              2 * ‖T‖ * ‖pearceyIntegrand 1 ((s : ℂ) * a) e T Z r‖ +
              ‖Z‖ * ‖pearceyIntegrand 0 ((s : ℂ) * a) e T Z r‖ := by
          simp
        _ ≤ 4 * (C3 * Real.exp (-r)) + 2 * ‖T‖ * (C1 * Real.exp (-r)) +
              ‖Z‖ * (C0 * Real.exp (-r)) := by gcongr
        _ = (4 * C3 + 2 * ‖T‖ * C1 + ‖Z‖ * C0) * Real.exp (-r) := by ring
    calc
      ‖a‖ * ‖4 * pearceyIntegrand 3 ((s : ℂ) * a) e T Z r +
          2 * T * pearceyIntegrand 1 ((s : ℂ) * a) e T Z r -
          I * Z * pearceyIntegrand 0 ((s : ℂ) * a) e T Z r‖
        ≤ ‖a‖ * ((4 * C3 + 2 * ‖T‖ * C1 + ‖Z‖ * C0) * Real.exp (-r)) :=
          mul_le_mul_of_nonneg_left hsum (norm_nonneg a)
      _ = C * Real.exp (-r) := by ring
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r _ s _
    set ζ : ℂ := (s : ℂ) * a + (r : ℂ) * e
    have hph : HasDerivAt (fun x : ℝ => pearceyPhase T Z ((x : ℂ) * a + (r : ℂ) * e))
        (I * (4 * ζ ^ 3 - 2 * T * ζ - Z) * a) s := by
      have h0 := hasDerivAt_pearceyPhase_affine T Z ((r : ℂ) * e) a s
      have heq : (fun x : ℝ => pearceyPhase T Z ((r : ℂ) * e + (x : ℂ) * a)) =
          fun x : ℝ => pearceyPhase T Z ((x : ℂ) * a + (r : ℂ) * e) := by
        ext x; ring_nf
      rw [heq] at h0
      convert h0 using 1
      simp only [ζ]
      ring
    have hexp := (hph.cexp).const_mul e
    have hF_eq : (fun x : ℝ => F x r) = fun x : ℝ => e * exp (pearceyPhase T Z ((x : ℂ) * a + (r : ℂ) * e)) := by
      ext x
      simp [F, pearceyIntegrand]
    rw [hF_eq]
    convert hexp using 1
    simp only [F', pearceyIntegrand, pow_zero, pow_one]
    have hI3 : (-I * ζ) ^ 3 = I * ζ ^ 3 := by
      rw [mul_pow]
      have : (-I) ^ 3 = I := by
        calc
          (-I) ^ 3 = -(I ^ 2 * I) := by ring
          _ = -(-1 * I) := by rw [I_sq]
          _ = I := by ring
      rw [this]
    rw [hI3]
    ring

lemma pearceyMoment_shift (k : ℕ) (a T Z : ℂ) :
    pearceyMoment k a T Z = pearceyMoment k 0 T Z := by
  induction k generalizing Z with
  | zero =>
    let g : ℝ → ℂ := fun s => pearceyMoment 0 ((s : ℂ) * a) T Z
    have hgderiv : ∀ s : ℝ, HasDerivAt g 0 s := fun s => by
      have h1 := (hasDerivAt_pearceyRayMoment_shift mul_rayDir₁_pow_four norm_rayDir₁ a T Z s).fun_neg
      have h2 := hasDerivAt_pearceyRayMoment_shift mul_rayDir₂_pow_four norm_rayDir₂ a T Z s
      have hsum := h1.fun_add h2
      have h0 : -(-a * exp (pearceyPhase T Z ((s : ℂ) * a))) +
          -a * exp (pearceyPhase T Z ((s : ℂ) * a)) = 0 := by ring
      rw [h0] at hsum
      exact hsum
    have hconst : ∀ s : ℝ, g s = g 0 := fun s =>
      is_const_of_deriv_eq_zero (fun x => (hgderiv x).differentiableAt)
        (fun x => (hgderiv x).deriv) s 0
    simpa [g] using hconst 1
  | succ k ih =>
    have heq : (fun z => pearceyMoment k a T z) = (fun z => pearceyMoment k 0 T z) :=
      funext ih
    rw [← deriv_pearceyMoment_Z k a T Z, ← deriv_pearceyMoment_Z k 0 T Z, heq]

lemma pearceyMoment_tendsto_zero_right (k : ℕ) (T Y : ℝ) :
    Tendsto (fun X : ℝ => pearceyMoment k 0 (T : ℂ) ((X : ℂ) + (Y : ℂ) * I)) atTop (nhds 0) := by
  have hray : ∀ {e : ℂ}, I * e ^ 4 = -1 → ‖e‖ = 1 → e.im < 0 →
      Tendsto (fun X : ℝ => pearceyRayMoment k (-I) e (T : ℂ) ((X : ℂ) + (Y : ℂ) * I))
        atTop (nhds 0) := by
    intro e he4 hen heim
    set C : ℝ := ∫ r in Ioi (0 : ℝ), ‖pearceyIntegrand k (-I) e (T : ℂ) ((Y : ℂ) * I) r‖
    have hint0 : IntegrableOn (fun r => ‖pearceyIntegrand k (-I) e (T : ℂ) ((Y : ℂ) * I) r‖)
        (Ioi (0 : ℝ)) :=
      (integrableOn_pearceyIntegrand k he4 hen (-I) (T : ℂ) ((Y : ℂ) * I)).norm
    refine squeeze_zero_norm' ?_ (by simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    have hpt : ∀ r ∈ Ioi (0 : ℝ),
        ‖pearceyIntegrand k (-I) e (T : ℂ) ((X : ℂ) + (Y : ℂ) * I) r‖ ≤
          Real.exp (-X) * ‖pearceyIntegrand k (-I) e (T : ℂ) ((Y : ℂ) * I) r‖ := by
      intro r hr
      set ζ : ℂ := -I + (r : ℂ) * e
      have hζim : ζ.im ≤ -1 := by
        have : ζ.im = -1 + r * e.im := by simp [ζ]
        rw [this]
        have : r * e.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr.le heim.le
        linarith
      have hph : pearceyPhase (T : ℂ) ((X : ℂ) + (Y : ℂ) * I) ζ =
          pearceyPhase (T : ℂ) ((Y : ℂ) * I) ζ - I * (X : ℂ) * ζ := by
        unfold pearceyPhase
        ring
      have hre : (pearceyPhase (T : ℂ) ((X : ℂ) + (Y : ℂ) * I) ζ).re ≤
          -X + (pearceyPhase (T : ℂ) ((Y : ℂ) * I) ζ).re := by
        rw [hph, sub_re]
        have hterm : (I * (X : ℂ) * ζ).re = -(X * ζ.im) := by
          simp [mul_re, mul_im]
        rw [hterm]
        nlinarith
      unfold pearceyIntegrand
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
      have hexp : Real.exp (pearceyPhase (T : ℂ) ((X : ℂ) + (Y : ℂ) * I) ζ).re ≤
          Real.exp (-X) * Real.exp (pearceyPhase (T : ℂ) ((Y : ℂ) * I) ζ).re := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr hre
      calc
        ‖e‖ * ‖(-I * ζ) ^ k‖ * Real.exp (pearceyPhase (T : ℂ) ((X : ℂ) + (Y : ℂ) * I) ζ).re
          ≤ ‖e‖ * ‖(-I * ζ) ^ k‖ *
            (Real.exp (-X) * Real.exp (pearceyPhase (T : ℂ) ((Y : ℂ) * I) ζ).re) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = Real.exp (-X) * (‖e‖ * ‖(-I * ζ) ^ k‖ *
            Real.exp (pearceyPhase (T : ℂ) ((Y : ℂ) * I) ζ).re) := by ring
    calc
      ‖pearceyRayMoment k (-I) e (T : ℂ) ((X : ℂ) + (Y : ℂ) * I)‖
        ≤ ∫ r in Ioi (0 : ℝ), ‖pearceyIntegrand k (-I) e (T : ℂ) ((X : ℂ) + (Y : ℂ) * I) r‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ r in Ioi (0 : ℝ),
            Real.exp (-X) * ‖pearceyIntegrand k (-I) e (T : ℂ) ((Y : ℂ) * I) r‖ := by
        refine setIntegral_mono_on
          (integrableOn_pearceyIntegrand k he4 hen (-I) (T : ℂ) ((X : ℂ) + (Y : ℂ) * I)).norm
          (hint0.const_mul _) measurableSet_Ioi hpt
      _ = C * Real.exp (-X) := by
        rw [integral_const_mul, mul_comm]
  have h1 := (hray mul_rayDir₁_pow_four norm_rayDir₁ rayDir₁_im_neg).neg
  have h2 := hray mul_rayDir₂_pow_four norm_rayDir₂ rayDir₂_im_neg
  have hsum : Tendsto (fun X : ℝ => pearceyMoment k (-I) (T : ℂ) ((X : ℂ) + (Y : ℂ) * I))
      atTop (nhds 0) := by
    simpa [pearceyMoment] using h1.add h2
  exact hsum.congr fun X => pearceyMoment_shift k (-I) (T : ℂ) ((X : ℂ) + (Y : ℂ) * I)

end PearceyString
