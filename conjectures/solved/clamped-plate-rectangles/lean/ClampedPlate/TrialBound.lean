module

public import ClampedPlate.SpectralBounds
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff BigOperators Topology Real Convolution

namespace ClampedPlate

def profile0 (L x : ℝ) : ℝ :=
  if |x| ≤ L / 2 then 1 + Real.cos (2 * Real.pi * x / L) else 0

def profile1 (L x : ℝ) : ℝ :=
  if |x| ≤ L / 2 then -(2 * Real.pi / L) * Real.sin (2 * Real.pi * x / L) else 0

def profile2 (L x : ℝ) : ℝ :=
  if |x| ≤ L / 2 then -(4 * Real.pi ^ 2 / L ^ 2) * Real.cos (2 * Real.pi * x / L) else 0

lemma profile0_eq_zero_of_gt {L x : ℝ} (hx : L / 2 < |x|) : profile0 L x = 0 := by
  simp [profile0, not_le.mpr hx]

lemma profile1_eq_zero_of_gt {L x : ℝ} (hx : L / 2 < |x|) : profile1 L x = 0 := by
  simp [profile1, not_le.mpr hx]

lemma profile2_eq_zero_of_gt {L x : ℝ} (hx : L / 2 < |x|) : profile2 L x = 0 := by
  simp [profile2, not_le.mpr hx]

lemma profile0_boundary {L : ℝ} (hL : 0 < L) :
    profile0 L (L / 2) = 0 ∧ profile0 L (-(L / 2)) = 0 := by
  have h1 : 2 * Real.pi * (L / 2) / L = Real.pi := by field_simp [ne_of_gt hL]
  have h2 : 2 * Real.pi * -(L / 2) / L = -Real.pi := by field_simp [ne_of_gt hL]
  have ha1 : |L / 2| = L / 2 := abs_of_pos (half_pos hL)
  have ha2 : |-(L / 2)| = L / 2 := by rw [abs_neg, ha1]
  constructor
  · simp only [profile0, ha1, le_refl, ↓reduceIte, h1, Real.cos_pi]; ring
  · simp only [profile0, ha2, le_refl, ↓reduceIte, h2, Real.cos_neg, Real.cos_pi]; ring

lemma profile1_boundary {L : ℝ} (hL : 0 < L) :
    profile1 L (L / 2) = 0 ∧ profile1 L (-(L / 2)) = 0 := by
  have h1 : 2 * Real.pi * (L / 2) / L = Real.pi := by field_simp [ne_of_gt hL]
  have h2 : 2 * Real.pi * -(L / 2) / L = -Real.pi := by field_simp [ne_of_gt hL]
  have ha1 : |L / 2| = L / 2 := abs_of_pos (half_pos hL)
  have ha2 : |-(L / 2)| = L / 2 := by rw [abs_neg, ha1]
  constructor
  · simp only [profile1, ha1, le_refl, ↓reduceIte, h1, Real.sin_pi]; ring
  · simp only [profile1, ha2, le_refl, ↓reduceIte, h2, Real.sin_neg, Real.sin_pi]; ring

lemma hasDerivAt_cos_base (L x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 + Real.cos (2 * Real.pi * y / L))
      (-(2 * Real.pi / L) * Real.sin (2 * Real.pi * x / L)) x := by
  have hlin : HasDerivAt (fun y : ℝ => 2 * Real.pi * y / L) (2 * Real.pi / L) x := by
    have h1 := (hasDerivAt_id x).const_mul (2 * Real.pi)
    have h2 := h1.div_const L
    simpa [mul_one] using h2
  have hcos := (Real.hasDerivAt_cos (2 * Real.pi * x / L)).comp x hlin
  have hadd := (hasDerivAt_const x (1 : ℝ)).add hcos
  exact hadd.congr_deriv (by ring)

lemma hasDerivAt_sin_base (L x : ℝ) :
    HasDerivAt (fun y : ℝ => -(2 * Real.pi / L) * Real.sin (2 * Real.pi * y / L))
      (-(4 * Real.pi ^ 2 / L ^ 2) * Real.cos (2 * Real.pi * x / L)) x := by
  have hlin : HasDerivAt (fun y : ℝ => 2 * Real.pi * y / L) (2 * Real.pi / L) x := by
    have h1 := (hasDerivAt_id x).const_mul (2 * Real.pi)
    have h2 := h1.div_const L
    simpa [mul_one] using h2
  have hsin := (Real.hasDerivAt_sin (2 * Real.pi * x / L)).comp x hlin
  have hmul := hsin.const_mul (-(2 * Real.pi / L))
  exact hmul.congr_deriv (by ring)

lemma hasDerivAt_profile0 {L : ℝ} (hL : 0 < L) (x : ℝ) :
    HasDerivAt (profile0 L) (profile1 L x) x := by
  by_cases hlt : |x| < L / 2
  · have hev : profile0 L =ᶠ[𝓝 x] fun y => 1 + Real.cos (2 * Real.pi * y / L) := by
      have hopen : IsOpen {y : ℝ | |y| < L / 2} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hlt] with y hy
      simp [profile0, le_of_lt hy]
    have hbase := hasDerivAt_cos_base L x
    have hval : profile1 L x = -(2 * Real.pi / L) * Real.sin (2 * Real.pi * x / L) := by
      simp [profile1, le_of_lt hlt]
    rw [hval]
    exact hbase.congr_of_eventuallyEq hev
  · by_cases hgt : L / 2 < |x|
    · have hev : profile0 L =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {y : ℝ | L / 2 < |y|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds hgt] with y hy
        exact profile0_eq_zero_of_gt hy
      rw [profile1_eq_zero_of_gt hgt]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    · have habs : |x| = L / 2 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hx_cases : x = L / 2 ∨ x = -(L / 2) := abs_eq (le_of_lt (half_pos hL)) |>.mp habs
      have hp0 : profile0 L x = 0 := by
        rcases hx_cases with rfl | rfl
        · exact (profile0_boundary hL).1
        · exact (profile0_boundary hL).2
      have hp1 : profile1 L x = 0 := by
        rcases hx_cases with rfl | rfl
        · exact (profile1_boundary hL).1
        · exact (profile1_boundary hL).2
      let g : ℝ → ℝ := fun y => 1 + Real.cos (2 * Real.pi * y / L)
      have hg_x : g x = 0 := by
        have := hp0
        simp only [profile0, habs, le_refl, ↓reduceIte] at this
        exact this
      have hgp_x : -(2 * Real.pi / L) * Real.sin (2 * Real.pi * x / L) = 0 := by
        have := hp1
        simp only [profile1, habs, le_refl, ↓reduceIte] at this
        exact this
      have hdg : HasDerivAt g 0 x := by
        rw [← hgp_x]
        exact hasDerivAt_cos_base L x
      rw [hp1, hasDerivAt_iff_isLittleO]
      have ho := (hasDerivAt_iff_isLittleO.mp hdg)
      rw [Asymptotics.isLittleO_iff] at ho ⊢
      intro c hc
      filter_upwards [ho hc] with y hy
      simp only [hp0, hg_x, sub_zero, smul_zero] at hy ⊢
      have hnorm : ‖profile0 L y‖ ≤ ‖g y‖ := by
        unfold profile0
        split_ifs
        · exact le_rfl
        · simp
      exact le_trans hnorm hy

lemma continuous_profile1 {L : ℝ} (hL : 0 < L) : Continuous (profile1 L) := by
  rw [continuous_iff_continuousAt]
  intro x
  let g : ℝ → ℝ := fun y => -(2 * Real.pi / L) * Real.sin (2 * Real.pi * y / L)
  have hg_cont : Continuous g := by fun_prop
  by_cases hlt : |x| < L / 2
  · have hev : profile1 L =ᶠ[𝓝 x] g := by
      have hopen : IsOpen {y : ℝ | |y| < L / 2} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hlt] with y hy
      simp [profile1, g, le_of_lt hy]
    exact hg_cont.continuousAt.congr hev.symm
  · by_cases hgt : L / 2 < |x|
    · have hev : profile1 L =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {y : ℝ | L / 2 < |y|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds hgt] with y hy
        exact profile1_eq_zero_of_gt hy
      exact continuousAt_const.congr hev.symm
    · have habs : |x| = L / 2 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hx_cases : x = L / 2 ∨ x = -(L / 2) := abs_eq (le_of_lt (half_pos hL)) |>.mp habs
      have hp1 : profile1 L x = 0 := by
        rcases hx_cases with rfl | rfl
        · exact (profile1_boundary hL).1
        · exact (profile1_boundary hL).2
      have hgx : g x = 0 := by
        have := hp1
        simp only [profile1, habs, le_refl, ↓reduceIte] at this
        exact this
      rw [ContinuousAt, hp1, Metric.tendsto_nhds]
      intro ε hε
      have hgtend : Tendsto g (𝓝 x) (𝓝 0) := by
        rw [← hgx]; exact hg_cont.continuousAt
      rw [Metric.tendsto_nhds] at hgtend
      filter_upwards [hgtend ε hε] with y hy
      simp only [Real.dist_eq, sub_zero] at hy ⊢
      have hle : |profile1 L y| ≤ |g y| := by
        unfold profile1
        split_ifs
        · exact le_rfl
        · simp
      exact lt_of_le_of_lt hle hy

lemma contDiff_one_profile0 {L : ℝ} (hL : 0 < L) : ContDiff ℝ 1 (profile0 L) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_profile0 hL x).differentiableAt, ?_⟩
  have hderiv : deriv (profile0 L) = profile1 L :=
    funext fun x => (hasDerivAt_profile0 hL x).deriv
  rw [hderiv]
  exact continuous_profile1 hL

lemma hasCompactSupport_profile0 {L : ℝ} (_hL : 0 < L) : HasCompactSupport (profile0 L) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(L / 2)) (b := L / 2)) ?_
  intro x hx
  simp only [Function.mem_support] at hx
  by_contra hnot
  have hgt : L / 2 < |x| := lt_of_not_ge fun hle => hnot (abs_le.mp hle)
  exact hx (profile0_eq_zero_of_gt hgt)

lemma hasCompactSupport_profile1 {L : ℝ} (_hL : 0 < L) : HasCompactSupport (profile1 L) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(L / 2)) (b := L / 2)) ?_
  intro x hx
  simp only [Function.mem_support] at hx
  by_contra hnot
  have hgt : L / 2 < |x| := lt_of_not_ge fun hle => hnot (abs_le.mp hle)
  exact hx (profile1_eq_zero_of_gt hgt)

lemma profile0_abs_le {L : ℝ} (x : ℝ) : |profile0 L x| ≤ 2 := by
  unfold profile0
  split_ifs
  · have h := Real.abs_cos_le_one (2 * Real.pi * x / L)
    have h1 := (abs_le.mp h).1
    have h2 := (abs_le.mp h).2
    rw [abs_le]; constructor <;> linarith
  · norm_num

lemma profile1_abs_le {L : ℝ} (hL : 0 < L) (x : ℝ) : |profile1 L x| ≤ 2 * Real.pi / L := by
  unfold profile1
  split_ifs
  · rw [abs_mul, abs_neg, abs_of_pos (div_pos (by positivity) hL)]
    have h := Real.abs_sin_le_one (2 * Real.pi * x / L)
    nlinarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) hL]
  · rw [abs_zero]; positivity

lemma profile2_abs_le {L : ℝ} (hL : 0 < L) (x : ℝ) : |profile2 L x| ≤ 4 * Real.pi ^ 2 / L ^ 2 := by
  unfold profile2
  split_ifs
  · rw [abs_mul, abs_neg, abs_of_pos (div_pos (by positivity) (sq_pos_of_pos hL))]
    have h := Real.abs_cos_le_one (2 * Real.pi * x / L)
    nlinarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (pow_pos Real.pi_pos 2)) (sq_pos_of_pos hL)]
  · rw [abs_zero]; positivity

lemma measurable_profile2 (L : ℝ) : Measurable (profile2 L) := by
  unfold profile2
  refine Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) ?_ measurable_const
  fun_prop

lemma integral_eq_intervalIntegral_of_abs_gt {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hzero : ∀ x : ℝ, R < |x| → f x = 0) :
    ∫ x : ℝ, f x = ∫ x in (-R)..R, f x := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  have h1 : ∫ x : ℝ, f x = ∫ x in Icc (-R) R, f x := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Icc (-R) R
    · simp [hx]
    · simp only [Set.indicator_of_notMem hx]
      have hgt : R < |x| := lt_of_not_ge fun hle => hx (abs_le.mp hle)
      exact hzero x hgt
  rw [h1, MeasureTheory.integral_Icc_eq_integral_Ioc]

lemma integral_profile0_sq {L : ℝ} (hL : 0 < L) :
    ∫ x : ℝ, (profile0 L x) ^ 2 = (3 / 2 : ℝ) * L := by
  rw [integral_eq_intervalIntegral_of_abs_gt (le_of_lt (half_pos hL))
    (fun x hx => by simp [profile0_eq_zero_of_gt hx])]
  have hcongr : ∫ x in (-(L / 2))..(L / 2), (profile0 L x) ^ 2 =
      ∫ x in (-(L / 2))..(L / 2), (1 + Real.cos (2 * Real.pi * x / L)) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have habs : |x| ≤ L / 2 := abs_le.mpr hx
    simp [profile0, habs]
  rw [hcongr]
  let F : ℝ → ℝ := fun x =>
    (3 / 2 : ℝ) * x + (L / Real.pi) * Real.sin (2 * Real.pi * x / L) +
      (L / (8 * Real.pi)) * Real.sin (4 * Real.pi * x / L)
  have hF : ∀ x ∈ Set.uIcc (-(L / 2)) (L / 2),
      HasDerivAt F ((1 + Real.cos (2 * Real.pi * x / L)) ^ 2) x := by
    intro x _
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hL' : L ≠ 0 := ne_of_gt hL
    have h1 : HasDerivAt (fun y : ℝ => (3 / 2 : ℝ) * y) (3 / 2 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (3 / 2 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ => (L / Real.pi) * Real.sin (2 * Real.pi * y / L))
        (2 * Real.cos (2 * Real.pi * x / L)) x := by
      have ha : HasDerivAt (fun y : ℝ => 2 * Real.pi * y / L) (2 * Real.pi / L) x := by
        simpa using ((hasDerivAt_id x).const_mul (2 * Real.pi)).div_const L
      have hb := ((Real.hasDerivAt_sin (2 * Real.pi * x / L)).comp x ha).const_mul (L / Real.pi)
      exact hb.congr_deriv (by field_simp [hpi, hL'])
    have h3 : HasDerivAt (fun y : ℝ => (L / (8 * Real.pi)) * Real.sin (4 * Real.pi * y / L))
        ((1 / 2 : ℝ) * Real.cos (4 * Real.pi * x / L)) x := by
      have ha : HasDerivAt (fun y : ℝ => 4 * Real.pi * y / L) (4 * Real.pi / L) x := by
        simpa using ((hasDerivAt_id x).const_mul (4 * Real.pi)).div_const L
      have hb := ((Real.hasDerivAt_sin (4 * Real.pi * x / L)).comp x ha).const_mul (L / (8 * Real.pi))
      exact hb.congr_deriv (by field_simp [hpi, hL']; ring)
    have hsum := (h1.add h2).add h3
    exact hsum.congr_deriv (by
      have h2x : 4 * Real.pi * x / L = 2 * (2 * Real.pi * x / L) := by ring
      rw [h2x, Real.cos_two_mul]
      ring)
  have hint : IntervalIntegrable (fun x : ℝ => (1 + Real.cos (2 * Real.pi * x / L)) ^ 2)
      volume (-(L / 2)) (L / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have ha1 : 2 * Real.pi * (L / 2) / L = Real.pi := by field_simp [ne_of_gt hL]
  have ha2 : 2 * Real.pi * (-(L / 2)) / L = -Real.pi := by field_simp [ne_of_gt hL]
  have hb1 : 4 * Real.pi * (L / 2) / L = 2 * Real.pi := by field_simp [ne_of_gt hL]; ring
  have hb2 : 4 * Real.pi * (-(L / 2)) / L = -(2 * Real.pi) := by field_simp [ne_of_gt hL]; ring
  simp only [F, ha1, ha2, hb1, hb2, Real.sin_pi, Real.sin_neg, Real.sin_two_pi]
  ring

lemma integral_profile1_sq {L : ℝ} (hL : 0 < L) :
    ∫ x : ℝ, (profile1 L x) ^ 2 = 2 * Real.pi ^ 2 / L := by
  rw [integral_eq_intervalIntegral_of_abs_gt (le_of_lt (half_pos hL))
    (fun x hx => by simp [profile1_eq_zero_of_gt hx])]
  have hcongr : ∫ x in (-(L / 2))..(L / 2), (profile1 L x) ^ 2 =
      ∫ x in (-(L / 2))..(L / 2), (-(2 * Real.pi / L) * Real.sin (2 * Real.pi * x / L)) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have habs : |x| ≤ L / 2 := abs_le.mpr hx
    simp [profile1, habs]
  rw [hcongr]
  let F : ℝ → ℝ := fun x =>
    (2 * Real.pi ^ 2 / L ^ 2) * (x - (L / (4 * Real.pi)) * Real.sin (4 * Real.pi * x / L))
  have hF : ∀ x ∈ Set.uIcc (-(L / 2)) (L / 2),
      HasDerivAt F ((-(2 * Real.pi / L) * Real.sin (2 * Real.pi * x / L)) ^ 2) x := by
    intro x _
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hL' : L ≠ 0 := ne_of_gt hL
    have ha : HasDerivAt (fun y : ℝ => 4 * Real.pi * y / L) (4 * Real.pi / L) x := by
      simpa using ((hasDerivAt_id x).const_mul (4 * Real.pi)).div_const L
    have hb := ((Real.hasDerivAt_sin (4 * Real.pi * x / L)).comp x ha).const_mul (L / (4 * Real.pi))
    have hc := ((hasDerivAt_id x).sub hb).const_mul (2 * Real.pi ^ 2 / L ^ 2)
    exact hc.congr_deriv (by
      have h2x : 4 * Real.pi * x / L = 2 * (2 * Real.pi * x / L) := by ring
      rw [h2x, Real.cos_two_mul', Real.cos_sq']
      field_simp [hpi, hL']
      ring)
  have hint : IntervalIntegrable (fun x : ℝ => (-(2 * Real.pi / L) * Real.sin (2 * Real.pi * x / L)) ^ 2)
      volume (-(L / 2)) (L / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have hb1 : 4 * Real.pi * (L / 2) / L = 2 * Real.pi := by field_simp [ne_of_gt hL]; ring
  have hb2 : 4 * Real.pi * (-(L / 2)) / L = -(2 * Real.pi) := by field_simp [ne_of_gt hL]; ring
  simp only [F, hb1, hb2, Real.sin_neg, Real.sin_two_pi]
  field_simp [ne_of_gt hL]
  ring

lemma integral_profile2_sq {L : ℝ} (hL : 0 < L) :
    ∫ x : ℝ, (profile2 L x) ^ 2 = 8 * Real.pi ^ 4 / L ^ 3 := by
  rw [integral_eq_intervalIntegral_of_abs_gt (le_of_lt (half_pos hL))
    (fun x hx => by simp [profile2_eq_zero_of_gt hx])]
  have hcongr : ∫ x in (-(L / 2))..(L / 2), (profile2 L x) ^ 2 =
      ∫ x in (-(L / 2))..(L / 2), (-(4 * Real.pi ^ 2 / L ^ 2) * Real.cos (2 * Real.pi * x / L)) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have habs : |x| ≤ L / 2 := abs_le.mpr hx
    simp [profile2, habs]
  rw [hcongr]
  let F : ℝ → ℝ := fun x =>
    (8 * Real.pi ^ 4 / L ^ 4) * (x + (L / (4 * Real.pi)) * Real.sin (4 * Real.pi * x / L))
  have hF : ∀ x ∈ Set.uIcc (-(L / 2)) (L / 2),
      HasDerivAt F ((-(4 * Real.pi ^ 2 / L ^ 2) * Real.cos (2 * Real.pi * x / L)) ^ 2) x := by
    intro x _
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hL' : L ≠ 0 := ne_of_gt hL
    have ha : HasDerivAt (fun y : ℝ => 4 * Real.pi * y / L) (4 * Real.pi / L) x := by
      simpa using ((hasDerivAt_id x).const_mul (4 * Real.pi)).div_const L
    have hb := ((Real.hasDerivAt_sin (4 * Real.pi * x / L)).comp x ha).const_mul (L / (4 * Real.pi))
    have hc := ((hasDerivAt_id x).add hb).const_mul (8 * Real.pi ^ 4 / L ^ 4)
    exact hc.congr_deriv (by
      have h2x : 4 * Real.pi * x / L = 2 * (2 * Real.pi * x / L) := by ring
      rw [h2x, Real.cos_two_mul]
      field_simp [hpi, hL']
      ring)
  have hint : IntervalIntegrable (fun x : ℝ => (-(4 * Real.pi ^ 2 / L ^ 2) * Real.cos (2 * Real.pi * x / L)) ^ 2)
      volume (-(L / 2)) (L / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have hb1 : 4 * Real.pi * (L / 2) / L = 2 * Real.pi := by field_simp [ne_of_gt hL]; ring
  have hb2 : 4 * Real.pi * (-(L / 2)) / L = -(2 * Real.pi) := by field_simp [ne_of_gt hL]; ring
  simp only [F, hb1, hb2, Real.sin_neg, Real.sin_two_pi]
  field_simp [ne_of_gt hL]
  ring

lemma integrable_of_bounded_support {F : ℝ → ℝ} {R M : ℝ}
    (hmeas : Measurable F) (_hM : 0 ≤ M)
    (hbound : ∀ x, |F x| ≤ M) (hsupp : ∀ x, R < |x| → F x = 0) :
    Integrable F := by
  have hind_int : Integrable (Set.indicator (Icc (-R) R) (fun _ : ℝ => M)) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  refine hind_int.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Icc (-R) R
  · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]; exact hbound x
  · rw [Set.indicator_of_notMem hx, Real.norm_eq_abs]
    have hgt : R < |x| := lt_of_not_ge fun hle => hx (abs_le.mp hle)
    simp [hsupp x hgt]

lemma convolution_l2_contraction {φ : ContDiffBump (0 : ℝ)} {F : ℝ → ℝ} {R M : ℝ}
    (_hR : 0 ≤ R) (hM : 0 ≤ M) (hmeas : Measurable F)
    (hbound : ∀ x, |F x| ≤ M) (hsupp : ∀ x, R < |x| → F x = 0) :
    ∫ x : ℝ, ((φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) x) ^ 2 ≤
      ∫ x : ℝ, (F x) ^ 2 := by
  let ρ := φ.normed volume
  let G := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F
  have hρ_cont : Continuous ρ := φ.continuous_normed
  have hρ_nn : ∀ y, 0 ≤ ρ y := φ.nonneg_normed
  have hρ_int1 : ∫ y : ℝ, ρ y = 1 := φ.integral_normed
  have hρ_int : Integrable ρ := hρ_cont.integrable_of_hasCompactSupport φ.hasCompactSupport_normed
  have hρ_supp : ∀ y, φ.rOut ≤ |y| → ρ y = 0 := by
    intro y hy
    by_contra hne
    have hmem : y ∈ Function.support ρ := hne
    rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
    linarith
  obtain ⟨Cρ, hCρ⟩ := hρ_cont.bounded_above_of_compact_support φ.hasCompactSupport_normed
  have hρ_le : ∀ x, ρ x ≤ Cρ := fun x => by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hρ_nn x)] using hCρ x
  have hCρ_nn : 0 ≤ Cρ := le_trans (hρ_nn 0) (hρ_le 0)
  have hG_eq : ∀ x, G x = ∫ y : ℝ, ρ y * F (x - y) := fun x => by
    simp [G, convolution_def]
  have hG_supp : ∀ x, R + φ.rOut < |x| → G x = 0 := by
    intro x hx
    rw [hG_eq x]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : φ.rOut ≤ |y|
    · simp [hρ_supp y hy]
    · have hxy : R < |x - y| := by
        have htri := abs_sub_abs_le_abs_sub x y
        linarith
      simp [hsupp (x - y) hxy]
  have hG_abs : ∀ x, |G x| ≤ M := by
    intro x
    rw [hG_eq x]
    calc |∫ y : ℝ, ρ y * F (x - y)|
        ≤ ∫ y : ℝ, |ρ y * F (x - y)| := abs_integral_le_integral_abs
      _ ≤ ∫ y : ℝ, ρ y * M := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (hρ_int.mul_const M) (Eventually.of_forall fun y => ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (hρ_nn y)]
          exact mul_le_mul_of_nonneg_left (hbound (x - y)) (hρ_nn y)
      _ = (∫ y : ℝ, ρ y) * M := integral_mul_const M ρ
      _ = M := by rw [hρ_int1, one_mul]
  have hpt : ∀ x : ℝ, (G x) ^ 2 ≤ ∫ y : ℝ, ρ y * (F (x - y)) ^ 2 := by
    intro x
    have hi1 : Integrable (fun y : ℝ => ρ y * F (x - y)) :=
      (hρ_int.mul_const M).mono'
        (hρ_cont.measurable.mul (hmeas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn y)]
          exact mul_le_mul_of_nonneg_left (hbound (x - y)) (hρ_nn y))
    have hi2 : Integrable (fun y : ℝ => ρ y * (F (x - y)) ^ 2) :=
      (hρ_int.mul_const (M ^ 2)).mono'
        (hρ_cont.measurable.mul ((hmeas.comp (measurable_const.sub measurable_id)).pow_const 2)).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn y), abs_of_nonneg (sq_nonneg _)]
          have hb : (F (x - y)) ^ 2 ≤ M ^ 2 := by
            have h1 := (abs_le.mp (hbound (x - y))).1
            have h2 := (abs_le.mp (hbound (x - y))).2
            nlinarith
          exact mul_le_mul_of_nonneg_left hb (hρ_nn y))
    have hnn : 0 ≤ ∫ y : ℝ, ρ y * (F (x - y) - G x) ^ 2 :=
      integral_nonneg fun y => mul_nonneg (hρ_nn y) (sq_nonneg _)
    have hexp : (fun y : ℝ => ρ y * (F (x - y) - G x) ^ 2) =
        fun y => (ρ y * (F (x - y)) ^ 2 - (2 * G x) * (ρ y * F (x - y))) + (G x) ^ 2 * ρ y := by
      ext y; ring
    have hsplit : ∫ y : ℝ, ((ρ y * (F (x - y)) ^ 2 - (2 * G x) * (ρ y * F (x - y))) + (G x) ^ 2 * ρ y) =
        (∫ y : ℝ, ρ y * (F (x - y)) ^ 2) - (2 * G x) * (∫ y : ℝ, ρ y * F (x - y)) +
          (G x) ^ 2 * (∫ y : ℝ, ρ y) := by
      rw [integral_add (f := fun y => ρ y * (F (x - y)) ^ 2 - (2 * G x) * (ρ y * F (x - y)))
        (g := fun y => (G x) ^ 2 * ρ y) (hi2.sub (hi1.const_mul _)) (hρ_int.const_mul _),
        integral_sub (f := fun y => ρ y * (F (x - y)) ^ 2)
        (g := fun y => (2 * G x) * (ρ y * F (x - y))) hi2 (hi1.const_mul _),
        integral_const_mul, integral_const_mul]
    rw [hexp, hsplit, hρ_int1, ← hG_eq x] at hnn
    linarith
  have hjoint : Integrable (Function.uncurry fun x y : ℝ => ρ y * (F (x - y)) ^ 2) := by
    let B : Set (ℝ × ℝ) := Icc (-(R + φ.rOut)) (R + φ.rOut) ×ˢ Icc (-φ.rOut) φ.rOut
    have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
    have hB_fin : (volume.prod volume) B ≠ ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
    have hind : Integrable (Set.indicator B (fun _ : ℝ × ℝ => Cρ * M ^ 2)) :=
      (integrableOn_const (hs := hB_fin)).integrable_indicator hB_meas
    have hmeas_u : Measurable (Function.uncurry fun x y : ℝ => ρ y * (F (x - y)) ^ 2) :=
      (hρ_cont.measurable.comp measurable_snd).mul
        ((hmeas.comp (measurable_fst.sub measurable_snd)).pow_const 2)
    refine hind.mono' hmeas_u.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rcases p with ⟨x, y⟩
    simp only [Function.uncurry_apply_pair]
    by_cases hp : (x, y) ∈ B
    · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn y),
        abs_of_nonneg (sq_nonneg _)]
      have hb : (F (x - y)) ^ 2 ≤ M ^ 2 := by
        have h1 := (abs_le.mp (hbound (x - y))).1
        have h2 := (abs_le.mp (hbound (x - y))).2
        nlinarith
      exact mul_le_mul (hρ_le y) hb (sq_nonneg _) hCρ_nn
    · rw [Set.indicator_of_notMem hp, Real.norm_eq_abs]
      have hzero : ρ y * (F (x - y)) ^ 2 = 0 := by
        by_cases hy : φ.rOut ≤ |y|
        · simp [hρ_supp y hy]
        · have hy_mem : y ∈ Icc (-φ.rOut) φ.rOut := abs_le.mp (le_of_not_ge hy)
          have hx_not : x ∉ Icc (-(R + φ.rOut)) (R + φ.rOut) := fun hx => hp ⟨hx, hy_mem⟩
          have hx_gt : R + φ.rOut < |x| := lt_of_not_ge fun hle => hx_not (abs_le.mp hle)
          have hxy : R < |x - y| := by
            have htri := abs_sub_abs_le_abs_sub x y
            linarith
          simp [hsupp (x - y) hxy]
      simp [hzero]
  have hG_cont : Continuous G :=
    φ.hasCompactSupport_normed.continuous_convolution_left _ hρ_cont
      (integrable_of_bounded_support hmeas hM hbound hsupp).locallyIntegrable
  have hGsq_int : Integrable (fun x : ℝ => (G x) ^ 2) :=
    integrable_of_bounded_support (R := R + φ.rOut) (hG_cont.measurable.pow_const 2) (sq_nonneg M)
      (fun x => by
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 := (abs_le.mp (hG_abs x)).1
        have h2 := (abs_le.mp (hG_abs x)).2
        nlinarith)
      (fun x hx => by simp [hG_supp x hx])
  have hstep1 : ∫ x : ℝ, (G x) ^ 2 ≤ ∫ x : ℝ, ∫ y : ℝ, ρ y * (F (x - y)) ^ 2 :=
    integral_mono hGsq_int hjoint.integral_prod_left hpt
  have hswap : ∫ x : ℝ, ∫ y : ℝ, ρ y * (F (x - y)) ^ 2 = ∫ x : ℝ, (F x) ^ 2 := by
    rw [integral_integral_swap hjoint]
    have hinner : ∀ y : ℝ, ∫ x : ℝ, ρ y * (F (x - y)) ^ 2 = ρ y * ∫ x : ℝ, (F x) ^ 2 := fun y => by
      rw [integral_const_mul, MeasureTheory.integral_sub_right_eq_self (fun z => (F z) ^ 2) y]
    simp_rw [hinner, integral_mul_const, hρ_int1, one_mul]
  exact le_trans hstep1 (le_of_eq hswap)

lemma convolution_l2_lower {φ : ContDiffBump (0 : ℝ)} {F : ℝ → ℝ} {R M η : ℝ}
    (_hR : 0 ≤ R) (hRhalf : R + φ.rOut ≤ 1 / 2) (hM : 0 ≤ M) (_hη : 0 ≤ η)
    (hcont : Continuous F) (hbound : ∀ x, |F x| ≤ M) (hsupp : ∀ x, R < |x| → F x = 0)
    (hosc : ∀ x y : ℝ, dist y x < φ.rOut → dist (F y) (F x) ≤ η) :
    (∫ x : ℝ, (F x) ^ 2) - 2 * M * η ≤
      ∫ x : ℝ, ((φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) x) ^ 2 := by
  let ρ := φ.normed volume
  let G := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F
  change (∫ x : ℝ, (F x) ^ 2) - 2 * M * η ≤ ∫ x : ℝ, (G x) ^ 2
  have hdist : ∀ x : ℝ, |G x - F x| ≤ η := fun x => by
    have := φ.dist_normed_convolution_le (μ := volume) hcont.aestronglyMeasurable
      (fun y hy => hosc x y hy)
    simpa [G, Real.dist_eq] using this
  have hG_supp : ∀ x, (1 / 2 : ℝ) < |x| → G x = 0 := by
    intro x hx
    simp only [G, convolution_def]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : φ.rOut ≤ |y|
    · have h0 : ρ y = 0 := by
        by_contra hne
        have hmem : y ∈ Function.support ρ := hne
        rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
        linarith
      simp [ρ, h0]
    · have hxy : R < |x - y| := by
        have htri := abs_sub_abs_le_abs_sub x y
        linarith
      simp [hsupp (x - y) hxy]
  have hF_supp : ∀ x, (1 / 2 : ℝ) < |x| → F x = 0 := fun x hx =>
    hsupp x (by linarith [φ.rOut_pos])
  rw [integral_eq_intervalIntegral_of_abs_gt (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (fun x hx => by simp [hF_supp x hx]),
    integral_eq_intervalIntegral_of_abs_gt (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (fun x hx => by simp [hG_supp x hx])]
  have hG_cont : Continuous G :=
    φ.hasCompactSupport_normed.continuous_convolution_left _ φ.continuous_normed
      hcont.locallyIntegrable
  have hpt : ∀ x ∈ Set.uIcc (-(1 / 2 : ℝ)) (1 / 2),
      (F x) ^ 2 - 2 * M * η ≤ (G x) ^ 2 := by
    intro x _
    have h1 := hbound x
    have h2 := hdist x
    have hprod : -(M * η) ≤ F x * (G x - F x) := by
      have habs : |F x * (G x - F x)| ≤ M * η := by
        rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hM
      linarith [(abs_le.mp habs).1]
    have hid : (G x) ^ 2 = (F x) ^ 2 + 2 * (F x * (G x - F x)) + (G x - F x) ^ 2 := by ring
    nlinarith [sq_nonneg (G x - F x)]
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)
    ((by fun_prop : Continuous fun x => (F x) ^ 2 - 2 * M * η).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x => (G x) ^ 2).intervalIntegrable _ _)
    (fun x hx => hpt x (by rwa [Set.uIcc_of_le (by norm_num)]))
  have hsub : ∫ x in (-(1 / 2 : ℝ))..(1 / 2), ((F x) ^ 2 - 2 * M * η) =
      (∫ x in (-(1 / 2 : ℝ))..(1 / 2), (F x) ^ 2) - 2 * M * η := by
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x => (F x) ^ 2).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const]
    norm_num
  linarith

lemma exists_mollified_profile1d {L η : ℝ} (hL0 : 0 < L) (hL1 : L < 1) (hη : 0 < η) :
    ∃ h : ℝ → ℝ,
      ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ Ioo (-(1 / 2 : ℝ)) (1 / 2) ∧
      (3 / 2 : ℝ) * L - 4 * η ≤ ∫ x : ℝ, (h x) ^ 2 ∧
      ∫ x : ℝ, (h x) ^ 2 ≤ (3 / 2 : ℝ) * L ∧
      2 * Real.pi ^ 2 / L - (4 * Real.pi / L) * η ≤ ∫ x : ℝ, (deriv h x) ^ 2 ∧
      ∫ x : ℝ, (deriv h x) ^ 2 ≤ 2 * Real.pi ^ 2 / L ∧
      ∫ x : ℝ, (deriv (deriv h) x) ^ 2 ≤ 8 * Real.pi ^ 4 / L ^ 3 := by
  have hcont0 : Continuous (profile0 L) := (contDiff_one_profile0 hL0).continuous
  have hcont1 : Continuous (profile1 L) := continuous_profile1 hL0
  have huc0 : UniformContinuous (profile0 L) :=
    (hasCompactSupport_profile0 hL0).uniformContinuous_of_continuous hcont0
  have huc1 : UniformContinuous (profile1 L) :=
    (hasCompactSupport_profile1 hL0).uniformContinuous_of_continuous hcont1
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp huc0 η hη
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuous_iff.mp huc1 η hη
  let ε : ℝ := min ((1 - L) / 4) (min δ₀ δ₁)
  have hε_pos : 0 < ε := lt_min (by linarith) (lt_min hδ₀_pos hδ₁_pos)
  have hε_gap : L / 2 + ε < 1 / 2 := by
    have : ε ≤ (1 - L) / 4 := min_le_left _ _
    linarith
  have hε_δ₀ : ε ≤ δ₀ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_δ₁ : ε ≤ δ₁ := le_trans (min_le_right _ _) (min_le_right _ _)
  let φ : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, half_pos hε_pos, half_lt_self hε_pos⟩
  let ρ : ℝ → ℝ := φ.normed volume
  let h : ℝ → ℝ := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] profile0 L
  have hρ_contDiff : ContDiff ℝ ∞ ρ := φ.contDiff_normed (n := ⊤)
  have hρ_comp : HasCompactSupport ρ := φ.hasCompactSupport_normed
  have hsmooth : ContDiff ℝ ∞ h :=
    hρ_comp.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ_contDiff
      hcont0.locallyIntegrable
  have hsupp_sub : Function.support h ⊆ Icc (-(L / 2 + ε)) (L / 2 + ε) := by
    intro x hx
    simp only [Function.mem_support] at hx
    by_contra hnot
    have hgt : L / 2 + ε < |x| := lt_of_not_ge fun hle => hnot (abs_le.mp hle)
    apply hx
    simp only [h, convolution_def]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : ε ≤ |y|
    · have h0 : ρ y = 0 := by
        by_contra hne
        have hmem : y ∈ Function.support ρ := hne
        rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
        change |y| < ε at hmem
        linarith
      simp [h0]
    · have hxy : L / 2 < |x - y| := by
        have htri := abs_sub_abs_le_abs_sub x y
        linarith
      simp [profile0_eq_zero_of_gt hxy]
  have hcomp : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_sub
  have htsupp : tsupport h ⊆ Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
    have hcl : tsupport h ⊆ Icc (-(L / 2 + ε)) (L / 2 + ε) :=
      closure_minimal hsupp_sub isClosed_Icc
    exact hcl.trans (Set.Icc_subset_Ioo (by linarith) (by linarith))
  have hderiv1 : deriv h = ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] profile1 L := by
    ext x
    have hd := (hasCompactSupport_profile0 hL0).hasDerivAt_convolution_right (μ := volume)
      (ContinuousLinearMap.lsmul ℝ ℝ) hρ_contDiff.continuous.locallyIntegrable
      (contDiff_one_profile0 hL0) x
    have hp1 : deriv (profile0 L) = profile1 L :=
      funext fun y => (hasDerivAt_profile0 hL0 y).deriv
    rw [hp1] at hd
    exact hd.deriv
  have hderiv2 : deriv (deriv h) = ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] profile2 L := by
    rw [hderiv1]
    ext x
    have hρ_c1 : ContDiff ℝ 1 ρ := hρ_contDiff.of_le (by exact_mod_cast le_top)
    have hd := hρ_comp.hasDerivAt_convolution_left (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ)
      hρ_c1 (hcont1.locallyIntegrable (μ := volume)) x
    rw [hd.deriv]
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hflip_lhs : ∫ y : ℝ, deriv ρ y * profile1 L (x - y) =
        ∫ t : ℝ, deriv ρ (x - t) * profile1 L t := by
      simpa [sub_sub_cancel] using
        MeasureTheory.integral_sub_left_eq_self (fun t => deriv ρ (x - t) * profile1 L t) volume x
    have hflip_rhs : ∫ y : ℝ, ρ y * profile2 L (x - y) =
        ∫ t : ℝ, ρ (x - t) * profile2 L t := by
      simpa [sub_sub_cancel] using
        MeasureTheory.integral_sub_left_eq_self (fun t => ρ (x - t) * profile2 L t) volume x
    rw [hflip_lhs, hflip_rhs]
    have hlhs_int : ∫ t : ℝ, deriv ρ (x - t) * profile1 L t =
        ∫ t in (-(L / 2))..(L / 2),
          (-(2 * Real.pi / L) * Real.sin (2 * Real.pi * t / L)) * deriv ρ (x - t) := by
      rw [integral_eq_intervalIntegral_of_abs_gt (le_of_lt (half_pos hL0))
        (fun t ht => by simp [profile1_eq_zero_of_gt ht])]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      simp [profile1, abs_le.mpr ht, mul_comm]
    have hrhs_int : ∫ t : ℝ, ρ (x - t) * profile2 L t =
        ∫ t in (-(L / 2))..(L / 2),
          (-(4 * Real.pi ^ 2 / L ^ 2) * Real.cos (2 * Real.pi * t / L)) * ρ (x - t) := by
      rw [integral_eq_intervalIntegral_of_abs_gt (le_of_lt (half_pos hL0))
        (fun t ht => by simp [profile2_eq_zero_of_gt ht])]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      simp [profile2, abs_le.mpr ht, mul_comm]
    rw [hlhs_int, hrhs_int]
    let u : ℝ → ℝ := fun t => -(2 * Real.pi / L) * Real.sin (2 * Real.pi * t / L)
    let u' : ℝ → ℝ := fun t => -(4 * Real.pi ^ 2 / L ^ 2) * Real.cos (2 * Real.pi * t / L)
    let v : ℝ → ℝ := fun t => -ρ (x - t)
    let v' : ℝ → ℝ := fun t => deriv ρ (x - t)
    have hv_deriv : ∀ t : ℝ, HasDerivAt v (v' t) t := by
      intro t
      have hsub : HasDerivAt (fun s : ℝ => x - s) (-1 : ℝ) t :=
        (hasDerivAt_id t).const_sub x
      have hρd : HasDerivAt ρ (deriv ρ (x - t)) (x - t) :=
        (hρ_c1.differentiable one_ne_zero (x - t)).hasDerivAt
      have hcomp := (hρd.comp t hsub).neg
      exact hcomp.congr_deriv (by ring)
    have hv'_cont : Continuous v' :=
      (hρ_c1.continuous_deriv le_rfl).comp (continuous_const.sub continuous_id)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := -(L / 2)) (b := L / 2)
      (u := u) (u' := u') (v := v) (v' := v')
      ((by fun_prop : Continuous u).continuousOn)
      ((hρ_contDiff.continuous.comp (continuous_const.sub continuous_id)).neg.continuousOn)
      (fun t _ => hasDerivAt_sin_base L t)
      (fun t _ => hv_deriv t)
      ((by fun_prop : Continuous u').intervalIntegrable _ _)
      (hv'_cont.intervalIntegrable _ _)
    have hu_b : u (L / 2) = 0 := by
      have := (profile1_boundary hL0).1
      have ha : |L / 2| = L / 2 := abs_of_pos (half_pos hL0)
      simpa [profile1, ha, u] using this
    have hu_a : u (-(L / 2)) = 0 := by
      have := (profile1_boundary hL0).2
      have ha : |-(L / 2)| = L / 2 := by rw [abs_neg, abs_of_pos (half_pos hL0)]
      simpa [profile1, ha, u] using this
    rw [hu_b, hu_a] at hibp
    have hneg_int : ∫ t in (-(L / 2))..(L / 2), u' t * (-ρ (x - t)) =
        -(∫ t in (-(L / 2))..(L / 2), u' t * ρ (x - t)) := by
      simp_rw [mul_neg, intervalIntegral.integral_neg]
    change ∫ t in (-(L / 2))..(L / 2), u t * v' t = ∫ t in (-(L / 2))..(L / 2), u' t * ρ (x - t)
    linarith [hibp, hneg_int]
  have hI0_le : ∫ x : ℝ, (h x) ^ 2 ≤ (3 / 2 : ℝ) * L := by
    rw [← integral_profile0_sq hL0]
    exact convolution_l2_contraction (le_of_lt (half_pos hL0)) (by norm_num : (0 : ℝ) ≤ 2)
      hcont0.measurable profile0_abs_le (fun _ hx => profile0_eq_zero_of_gt hx)
  have hI0_ge : (3 / 2 : ℝ) * L - 4 * η ≤ ∫ x : ℝ, (h x) ^ 2 := by
    have h1 := convolution_l2_lower (φ := φ) (F := profile0 L) (R := L / 2) (M := 2) (η := η)
      (le_of_lt (half_pos hL0)) (le_of_lt hε_gap) (by norm_num) (le_of_lt hη)
      hcont0 profile0_abs_le (fun _ hx => profile0_eq_zero_of_gt hx)
      (fun x y hxy => le_of_lt (hδ₀ (lt_of_lt_of_le hxy hε_δ₀)))
    rw [integral_profile0_sq hL0] at h1
    change (3 / 2 : ℝ) * L - 2 * 2 * η ≤ ∫ x : ℝ, (h x) ^ 2 at h1
    linarith
  have hI1_le : ∫ x : ℝ, (deriv h x) ^ 2 ≤ 2 * Real.pi ^ 2 / L := by
    rw [hderiv1, ← integral_profile1_sq hL0]
    exact convolution_l2_contraction (le_of_lt (half_pos hL0)) (by positivity)
      hcont1.measurable (profile1_abs_le hL0) (fun _ hx => profile1_eq_zero_of_gt hx)
  have hI1_ge : 2 * Real.pi ^ 2 / L - (4 * Real.pi / L) * η ≤ ∫ x : ℝ, (deriv h x) ^ 2 := by
    rw [hderiv1]
    have h1 := convolution_l2_lower (φ := φ) (F := profile1 L) (R := L / 2)
      (M := 2 * Real.pi / L) (η := η)
      (le_of_lt (half_pos hL0)) (le_of_lt hε_gap) (by positivity) (le_of_lt hη)
      hcont1 (profile1_abs_le hL0) (fun _ hx => profile1_eq_zero_of_gt hx)
      (fun x y hxy => le_of_lt (hδ₁ (lt_of_lt_of_le hxy hε_δ₁)))
    rw [integral_profile1_sq hL0] at h1
    change 2 * Real.pi ^ 2 / L - 2 * (2 * Real.pi / L) * η ≤
      ∫ x : ℝ, (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] profile1 L) x ^ 2 at h1
    linarith [h1, show 2 * (2 * Real.pi / L) * η = (4 * Real.pi / L) * η by ring]
  have hI2_le : ∫ x : ℝ, (deriv (deriv h) x) ^ 2 ≤ 8 * Real.pi ^ 4 / L ^ 3 := by
    rw [hderiv2, ← integral_profile2_sq hL0]
    exact convolution_l2_contraction (le_of_lt (half_pos hL0)) (by positivity)
      (measurable_profile2 L) (profile2_abs_le hL0) (fun _ hx => profile2_eq_zero_of_gt hx)
  exact ⟨h, hsmooth, hcomp, htsupp, hI0_ge, hI0_le, hI1_ge, hI1_le, hI2_le⟩

def tensorFun {d : ℕ} (h : ℝ → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, h (x i)

private lemma differentiableAt_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (x : E) (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      ext y; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_finset_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun y => ∏ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const (c := (1 : ℝ))
  | insert a s ha ih =>
    have hfun : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      ext y; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isTestFun_tensorFun {d : ℕ} {h : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (ht : tsupport h ⊆ Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    IsTestFun (unitCube d) (tensorFun h) := by
  have hcd : ContDiff ℝ ∞ (tensorFun (d := d) h) :=
    contDiff_finset_prod Finset.univ (fun (i : Fin d) (z : Fin d → ℝ) => h (z i))
      fun i _ => hs.comp (contDiff_apply ℝ (fun _ : Fin d => ℝ) i)
  let K : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d => tsupport h
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ => hc
  have hK_closed : IsClosed K := isClosed_set_pi fun _ _ => isClosed_closure
  have hsupp : Function.support (tensorFun (d := d) h) ⊆ K := by
    intro x hx
    simp only [Function.mem_support, tensorFun] at hx
    intro i _
    apply subset_tsupport h
    simp only [Function.mem_support]
    intro h0
    exact hx (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have hcomp : HasCompactSupport (tensorFun (d := d) h) :=
    HasCompactSupport.of_support_subset_isCompact hK_comp hsupp
  have hts : tsupport (tensorFun (d := d) h) ⊆ unitCube d := by
    have hcl : tsupport (tensorFun (d := d) h) ⊆ K := closure_minimal hsupp hK_closed
    refine hcl.trans fun x hx i hi => ht (hx i hi)
  exact ⟨hcd, hcomp, hts⟩

lemma partialDeriv_tensorFun {d : ℕ} {h : ℝ → ℝ} (hd : Differentiable ℝ h)
    (j : Fin d) (x : Fin d → ℝ) :
    partialDeriv j (tensorFun h) x =
      ∏ i : Fin d, (if i = j then deriv h (x i) else h (x i)) := by
  have hten_diff : Differentiable ℝ (tensorFun (d := d) h) := fun y =>
    differentiableAt_finset_prod Finset.univ (fun (i : Fin d) (z : Fin d → ℝ) => h (z i)) y
      fun i _ => (hd (y i)).comp y (differentiableAt_apply (𝕜 := ℝ) i y)
  have h1 := hasDerivAt_update hten_diff x j (x j)
  rw [Function.update_eq_self] at h1
  have h2 : HasDerivAt (fun t : ℝ => tensorFun h (Function.update x j t))
      (deriv h (x j) * ∏ i ∈ Finset.univ.erase j, h (x i)) (x j) := by
    have hfun : (fun t : ℝ => tensorFun h (Function.update x j t)) =
        fun t => h t * ∏ i ∈ Finset.univ.erase j, h (x i) := by
      ext t
      simp only [tensorFun]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => h (Function.update x j t i)) (Finset.mem_univ j)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hfun]
    exact (hd (x j)).hasDerivAt.mul_const _
  rw [h1.unique h2]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => if i = j then deriv h (x i) else h (x i))
    (Finset.mem_univ j)]
  simp only [↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  simp [Finset.ne_of_mem_erase hi]

lemma secondPartial_diag_tensorFun {d : ℕ} {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h)
    (j : Fin d) (x : Fin d → ℝ) :
    secondPartial j j (tensorFun h) x =
      ∏ i : Fin d, (if i = j then deriv (deriv h) (x i) else h (x i)) := by
  have hd : Differentiable ℝ h := hs.differentiable (by simp)
  have hdd : Differentiable ℝ (deriv h) :=
    ((by simpa using hs : ContDiff ℝ (∞ + 1) h).deriv').differentiable (by simp)
  have hpd_eq : partialDeriv j (tensorFun (d := d) h) =
      fun y => ∏ i : Fin d, (if i = j then deriv h (y i) else h (y i)) :=
    funext fun y => partialDeriv_tensorFun hd j y
  have hpd_diff : Differentiable ℝ (partialDeriv j (tensorFun (d := d) h)) := by
    rw [hpd_eq]
    intro y
    refine differentiableAt_finset_prod Finset.univ
      (fun (i : Fin d) (z : Fin d → ℝ) => if i = j then deriv h (z i) else h (z i)) y fun i _ => ?_
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; exact (hdd (y i)).comp y (differentiableAt_apply (𝕜 := ℝ) i y)
    · simp only [hij, ↓reduceIte]; exact (hd (y i)).comp y (differentiableAt_apply (𝕜 := ℝ) i y)
  have h1 := hasDerivAt_update hpd_diff x j (x j)
  rw [Function.update_eq_self] at h1
  have h2 : HasDerivAt (fun t : ℝ => partialDeriv j (tensorFun h) (Function.update x j t))
      (deriv (deriv h) (x j) * ∏ i ∈ Finset.univ.erase j, h (x i)) (x j) := by
    have hfun : (fun t : ℝ => partialDeriv j (tensorFun h) (Function.update x j t)) =
        fun t => deriv h t * ∏ i ∈ Finset.univ.erase j, h (x i) := by
      ext t
      rw [hpd_eq]
      dsimp only
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i => if i = j then deriv h (Function.update x j t i) else h (Function.update x j t i))
        (Finset.mem_univ j)]
      simp only [↓reduceIte, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne := Finset.ne_of_mem_erase hi
      simp [hne]
    rw [hfun]
    exact (hdd (x j)).hasDerivAt.mul_const _
  change partialDeriv j (partialDeriv j (tensorFun h)) x = _
  rw [h1.unique h2]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i => if i = j then deriv (deriv h) (x i) else h (x i)) (Finset.mem_univ j)]
  simp only [↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  simp [Finset.ne_of_mem_erase hi]

lemma secondPartial_offdiag_tensorFun {d : ℕ} {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h)
    {j k : Fin d} (hjk : j ≠ k) (x : Fin d → ℝ) :
    secondPartial j k (tensorFun h) x =
      ∏ i : Fin d, (if i = j ∨ i = k then deriv h (x i) else h (x i)) := by
  have hd : Differentiable ℝ h := hs.differentiable (by simp)
  have hdd : Differentiable ℝ (deriv h) :=
    ((by simpa using hs : ContDiff ℝ (∞ + 1) h).deriv').differentiable (by simp)
  have hpd_eq : partialDeriv k (tensorFun (d := d) h) =
      fun y => ∏ i : Fin d, (if i = k then deriv h (y i) else h (y i)) :=
    funext fun y => partialDeriv_tensorFun hd k y
  have hpd_diff : Differentiable ℝ (partialDeriv k (tensorFun (d := d) h)) := by
    rw [hpd_eq]
    intro y
    refine differentiableAt_finset_prod Finset.univ
      (fun (i : Fin d) (z : Fin d → ℝ) => if i = k then deriv h (z i) else h (z i)) y fun i _ => ?_
    by_cases hik : i = k
    · subst hik; simp only [↓reduceIte]; exact (hdd (y i)).comp y (differentiableAt_apply (𝕜 := ℝ) i y)
    · simp only [hik, ↓reduceIte]; exact (hd (y i)).comp y (differentiableAt_apply (𝕜 := ℝ) i y)
  have h1 := hasDerivAt_update hpd_diff x j (x j)
  rw [Function.update_eq_self] at h1
  have h2 : HasDerivAt (fun t : ℝ => partialDeriv k (tensorFun h) (Function.update x j t))
      (deriv h (x j) * ∏ i ∈ Finset.univ.erase j, (if i = k then deriv h (x i) else h (x i))) (x j) := by
    have hfun : (fun t : ℝ => partialDeriv k (tensorFun h) (Function.update x j t)) =
        fun t => h t * ∏ i ∈ Finset.univ.erase j, (if i = k then deriv h (x i) else h (x i)) := by
      ext t
      rw [hpd_eq]
      dsimp only
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i => if i = k then deriv h (Function.update x j t i) else h (Function.update x j t i))
        (Finset.mem_univ j)]
      simp only [hjk, ↓reduceIte, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne := Finset.ne_of_mem_erase hi
      rw [Function.update_of_ne hne]
    rw [hfun]
    exact (hd (x j)).hasDerivAt.mul_const _
  change partialDeriv j (partialDeriv k (tensorFun h)) x = _
  rw [h1.unique h2]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i => if i = j ∨ i = k then deriv h (x i) else h (x i)) (Finset.mem_univ j)]
  simp only [true_or, ↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  simp [Finset.ne_of_mem_erase hi]

lemma integral_tensorFun_sq {d : ℕ} (h : ℝ → ℝ) :
    ∫ x : Fin d → ℝ, (tensorFun h x) ^ 2 = (∫ t : ℝ, (h t) ^ 2) ^ d := by
  have hfun : (fun x : Fin d → ℝ => (tensorFun h x) ^ 2) =
      fun x => ∏ i : Fin d, (h (x i)) ^ 2 := by
    ext x; simp [tensorFun, Finset.prod_pow]
  rw [hfun, MeasureTheory.integral_fintype_prod_volume_eq_prod (f := fun (_ : Fin d) (t : ℝ) => (h t) ^ 2)]
  simp

lemma integral_partialDeriv_tensorFun_sq {d : ℕ} {h : ℝ → ℝ} (hd : Differentiable ℝ h)
    (j : Fin d) :
    ∫ x : Fin d → ℝ, (partialDeriv j (tensorFun h) x) ^ 2 =
      (∫ t : ℝ, (deriv h t) ^ 2) * (∫ t : ℝ, (h t) ^ 2) ^ (d - 1) := by
  have hfun : (fun x : Fin d → ℝ => (partialDeriv j (tensorFun h) x) ^ 2) =
      fun x => ∏ i : Fin d, (if i = j then (deriv h (x i)) ^ 2 else (h (x i)) ^ 2) := by
    ext x
    rw [partialDeriv_tensorFun hd j x, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => by split_ifs <;> rfl
  rw [hfun, MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (i : Fin d) (t : ℝ) => if i = j then (deriv h t) ^ 2 else (h t) ^ 2)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [↓reduceIte]
  congr 1
  have hprod : ∏ i ∈ Finset.univ.erase j,
      ∫ x : ℝ, (if i = j then (deriv h x) ^ 2 else (h x) ^ 2) =
      ∏ _i ∈ Finset.univ.erase j, ∫ x : ℝ, (h x) ^ 2 :=
    Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
  rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin]

lemma integral_secondPartial_diag_tensorFun_sq {d : ℕ} {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h)
    (j : Fin d) :
    ∫ x : Fin d → ℝ, (secondPartial j j (tensorFun h) x) ^ 2 =
      (∫ t : ℝ, (deriv (deriv h) t) ^ 2) * (∫ t : ℝ, (h t) ^ 2) ^ (d - 1) := by
  have hfun : (fun x : Fin d → ℝ => (secondPartial j j (tensorFun h) x) ^ 2) =
      fun x => ∏ i : Fin d, (if i = j then (deriv (deriv h) (x i)) ^ 2 else (h (x i)) ^ 2) := by
    ext x
    rw [secondPartial_diag_tensorFun hs j x, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => by split_ifs <;> rfl
  rw [hfun, MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (i : Fin d) (t : ℝ) => if i = j then (deriv (deriv h) t) ^ 2 else (h t) ^ 2)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [↓reduceIte]
  congr 1
  have hprod : ∏ i ∈ Finset.univ.erase j,
      ∫ x : ℝ, (if i = j then (deriv (deriv h) x) ^ 2 else (h x) ^ 2) =
      ∏ _i ∈ Finset.univ.erase j, ∫ x : ℝ, (h x) ^ 2 :=
    Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
  rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin]

lemma integral_secondPartial_offdiag_tensorFun_sq {d : ℕ} {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h)
    {j k : Fin d} (hjk : j ≠ k) :
    ∫ x : Fin d → ℝ, (secondPartial j k (tensorFun h) x) ^ 2 =
      (∫ t : ℝ, (deriv h t) ^ 2) ^ 2 * (∫ t : ℝ, (h t) ^ 2) ^ (d - 2) := by
  have hfun : (fun x : Fin d → ℝ => (secondPartial j k (tensorFun h) x) ^ 2) =
      fun x => ∏ i : Fin d, (if i = j ∨ i = k then (deriv h (x i)) ^ 2 else (h (x i)) ^ 2) := by
    ext x
    rw [secondPartial_offdiag_tensorFun hs hjk x, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => by split_ifs <;> rfl
  rw [hfun, MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (i : Fin d) (t : ℝ) => if i = j ∨ i = k then (deriv h t) ^ 2 else (h t) ^ 2)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase j) _ hk_mem]
  simp only [true_or, or_true, ↓reduceIte]
  have hprod : ∏ i ∈ (Finset.univ.erase j).erase k,
      ∫ x : ℝ, (if i = j ∨ i = k then (deriv h x) ^ 2 else (h x) ^ 2) =
      ∏ _i ∈ (Finset.univ.erase j).erase k, ∫ x : ℝ, (h x) ^ 2 :=
    Finset.prod_congr rfl fun i hi => by
      have hik : i ≠ k := Finset.ne_of_mem_erase hi
      have hij : i ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      simp [hij, hik]
  rw [hprod, Finset.prod_const, Finset.card_erase_of_mem hk_mem,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, Nat.sub_sub]
  ring

lemma clampedPlateEigenvalue_set_nonempty {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    { r : ℝ | ∃ u : (Fin d → ℝ) → ℝ,
      IsTestFun (openBox a) u ∧
      (0 < ∫ x in openBox a, (u x) ^ 2) ∧
      r = (∫ x in openBox a, (laplacian u x) ^ 2) / (∫ x in openBox a, (u x) ^ 2) }.Nonempty := by
  obtain ⟨h, hs, hc, ht, hI0_ge, _, _, _, _⟩ :=
    exists_mollified_profile1d (L := 1 / 2) (η := 1 / 16) (by norm_num) (by norm_num) (by norm_num)
  have hI0_pos : 0 < ∫ t : ℝ, (h t) ^ 2 := by linarith
  have hU : IsTestFun (unitCube d) (tensorFun h) := isTestFun_tensorFun hs hc ht
  let u : (Fin d → ℝ) → ℝ := rescaleTestFun (fun i => (a i)⁻¹) (tensorFun h)
  have hu : IsTestFun (openBox a) u := hU.unscale ha
  have hresc : rescaleTestFun a u = tensorFun h := by
    ext x; simp only [rescaleTestFun, u]
    congr 1; ext i; field_simp [ne_of_gt (ha i)]
  have hmeas : MeasurableSet (openBox a) := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hpos : 0 < ∫ x in openBox a, (u x) ^ 2 := by
    rw [hu.integral_sq_on_eq hmeas, integral_sq_unscaled ha hu, hresc, integral_tensorFun_sq]
    exact mul_pos (Finset.prod_pos fun i _ => ha i) (pow_pos hI0_pos d)
  exact ⟨_, u, hu, hpos, rfl⟩

lemma clampedBucklingEigenvalue_set_nonempty {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : ∀ i, 0 < a i) :
    { r : ℝ | ∃ u : (Fin (n + 1) → ℝ) → ℝ,
      IsTestFun (openBox a) u ∧
      (0 < ∫ x in openBox a, gradSq u x) ∧
      r = (∫ x in openBox a, (laplacian u x) ^ 2) / (∫ x in openBox a, gradSq u x) }.Nonempty := by
  obtain ⟨h, hs, hc, ht, hI0_ge, _, hI1_ge, _, _⟩ :=
    exists_mollified_profile1d (L := 1 / 2) (η := 1 / 16) (by norm_num) (by norm_num) (by norm_num)
  have hI0_pos : 0 < ∫ t : ℝ, (h t) ^ 2 := by linarith
  have hI1_pos : 0 < ∫ t : ℝ, (deriv h t) ^ 2 := by
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    nlinarith
  have hU : IsTestFun (unitCube (n + 1)) (tensorFun h) := isTestFun_tensorFun hs hc ht
  let u : (Fin (n + 1) → ℝ) → ℝ := rescaleTestFun (fun i => (a i)⁻¹) (tensorFun h)
  have hu : IsTestFun (openBox a) u := hU.unscale ha
  have hresc : rescaleTestFun a u = tensorFun h := by
    ext x; simp only [rescaleTestFun, u]
    congr 1; ext i; field_simp [ne_of_gt (ha i)]
  have hmeas : MeasurableSet (openBox a) := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hpos : 0 < ∫ x in openBox a, gradSq u x := by
    rw [hu.integral_gradSq_on_eq hmeas, integral_gradSq_unscaled ha hu, hresc]
    refine mul_pos (Finset.prod_pos fun i _ => ha i) ?_
    refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
    rw [integral_partialDeriv_tensorFun_sq (hs.differentiable (by simp)) i]
    exact mul_pos (inv_pos.mpr (sq_pos_of_pos (ha i)))
      (mul_pos hI1_pos (pow_pos hI0_pos n))
  exact ⟨_, u, hu, hpos, rfl⟩

lemma clampedPlateEigenvalue_bddBelow {d : ℕ} (a : Fin d → ℝ) :
    BddBelow { r : ℝ | ∃ u : (Fin d → ℝ) → ℝ,
      IsTestFun (openBox a) u ∧
      (0 < ∫ x in openBox a, (u x) ^ 2) ∧
      r = (∫ x in openBox a, (laplacian u x) ^ 2) / (∫ x in openBox a, (u x) ^ 2) } := by
  refine ⟨0, ?_⟩
  rintro r ⟨u, _, hpos, rfl⟩
  exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (le_of_lt hpos)

lemma clampedBucklingEigenvalue_bddBelow {d : ℕ} (a : Fin d → ℝ) :
    BddBelow { r : ℝ | ∃ u : (Fin d → ℝ) → ℝ,
      IsTestFun (openBox a) u ∧
      (0 < ∫ x in openBox a, gradSq u x) ∧
      r = (∫ x in openBox a, (laplacian u x) ^ 2) / (∫ x in openBox a, gradSq u x) } := by
  refine ⟨0, ?_⟩
  rintro r ⟨u, _, hpos, rfl⟩
  exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (le_of_lt hpos)

lemma clampedPlateEigenvalue_le_of_unitCube {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u) (hpos : 0 < ∫ x, (u x) ^ 2) :
    clampedPlateEigenvalue (fun _ : Fin d => 1) ≤
      (∫ x, (laplacian u x) ^ 2) / (∫ x, (u x) ^ 2) := by
  have hmeas : MeasurableSet (unitCube d) := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hpos' : 0 < ∫ x in openBox (fun _ : Fin d => 1), (u x) ^ 2 := by
    change 0 < ∫ x in unitCube d, (u x) ^ 2
    rwa [hu.integral_sq_on_eq hmeas]
  have hmem : (∫ x, (laplacian u x) ^ 2) / (∫ x, (u x) ^ 2) ∈
      { r : ℝ | ∃ v : (Fin d → ℝ) → ℝ,
        IsTestFun (openBox (fun _ : Fin d => 1)) v ∧
        (0 < ∫ x in openBox (fun _ : Fin d => 1), (v x) ^ 2) ∧
        r = (∫ x in openBox (fun _ : Fin d => 1), (laplacian v x) ^ 2) /
            (∫ x in openBox (fun _ : Fin d => 1), (v x) ^ 2) } :=
    ⟨u, hu, hpos', by
      change (∫ x, (laplacian u x) ^ 2) / (∫ x, (u x) ^ 2) =
        (∫ x in unitCube d, (laplacian u x) ^ 2) / (∫ x in unitCube d, (u x) ^ 2)
      rw [hu.integral_laplacian_sq_on_eq hmeas, hu.integral_sq_on_eq hmeas]⟩
  exact csInf_le (clampedPlateEigenvalue_bddBelow _) hmem

lemma clampedBucklingEigenvalue_le_of_unitCube {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : IsTestFun (unitCube d) u) (hpos : 0 < ∫ x, gradSq u x) :
    clampedBucklingEigenvalue (fun _ : Fin d => 1) ≤
      (∫ x, (laplacian u x) ^ 2) / (∫ x, gradSq u x) := by
  have hmeas : MeasurableSet (unitCube d) := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hpos' : 0 < ∫ x in openBox (fun _ : Fin d => 1), gradSq u x := by
    change 0 < ∫ x in unitCube d, gradSq u x
    rwa [hu.integral_gradSq_on_eq hmeas]
  have hmem : (∫ x, (laplacian u x) ^ 2) / (∫ x, gradSq u x) ∈
      { r : ℝ | ∃ v : (Fin d → ℝ) → ℝ,
        IsTestFun (openBox (fun _ : Fin d => 1)) v ∧
        (0 < ∫ x in openBox (fun _ : Fin d => 1), gradSq v x) ∧
        r = (∫ x in openBox (fun _ : Fin d => 1), (laplacian v x) ^ 2) /
            (∫ x in openBox (fun _ : Fin d => 1), gradSq v x) } :=
    ⟨u, hu, hpos', by
      change (∫ x, (laplacian u x) ^ 2) / (∫ x, gradSq u x) =
        (∫ x in unitCube d, (laplacian u x) ^ 2) / (∫ x in unitCube d, gradSq u x)
      rw [hu.integral_laplacian_sq_on_eq hmeas, hu.integral_gradSq_on_eq hmeas]⟩
  exact csInf_le (clampedBucklingEigenvalue_bddBelow _) hmem

lemma clampedPlate2D_unit_eq :
    clampedPlate2D 1 1 = clampedPlateEigenvalue (fun _ : Fin 2 => 1) := by
  unfold clampedPlate2D
  congr 1; ext i; match i with | 0 => rfl | 1 => rfl

lemma clampedBuckling2D_unit_eq :
    clampedBuckling2D 1 1 = clampedBucklingEigenvalue (fun _ : Fin 2 => 1) := by
  unfold clampedBuckling2D
  congr 1; ext i; match i with | 0 => rfl | 1 => rfl

lemma clampedPlate3D_unit_eq :
    clampedPlate3D 1 1 1 = clampedPlateEigenvalue (fun _ : Fin 3 => 1) := by
  unfold clampedPlate3D
  congr 1; ext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl

lemma clampedPlate2D_unit_ge : 12 * Real.pi ^ 4 ≤ clampedPlate2D 1 1 := by
  rw [clampedPlate2D_unit_eq]
  refine le_csInf (clampedPlateEigenvalue_set_nonempty (fun _ => zero_lt_one)) ?_
  rintro r ⟨u, hu, hpos, rfl⟩
  have hmeas : MeasurableSet (unitCube 2) := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hu' : IsTestFun (unitCube 2) u := hu
  change 0 < ∫ x in unitCube 2, (u x) ^ 2 at hpos
  change 12 * Real.pi ^ 4 ≤ (∫ x in unitCube 2, (laplacian u x) ^ 2) / (∫ x in unitCube 2, (u x) ^ 2)
  rw [hu'.integral_sq_on_eq hmeas] at hpos
  rw [hu'.integral_laplacian_sq_on_eq hmeas, hu'.integral_sq_on_eq hmeas,
    le_div_iff₀ hpos, integral_laplacian_sq hu']
  simp only [Fin.sum_univ_two]
  have h00 := beam_1d hu' 0
  have h11 := beam_1d hu' 1
  have h01 := poincare_mixed_u hu' (0 : Fin 2) (1 : Fin 2)
  have h10 := poincare_mixed_u hu' (1 : Fin 2) (0 : Fin 2)
  linarith

lemma clampedBuckling2D_unit_ge : 5 * Real.pi ^ 2 ≤ clampedBuckling2D 1 1 := by
  rw [clampedBuckling2D_unit_eq]
  refine le_csInf (clampedBucklingEigenvalue_set_nonempty (fun _ => zero_lt_one)) ?_
  rintro r ⟨u, hu, hpos, rfl⟩
  have hmeas : MeasurableSet (unitCube 2) := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hu' : IsTestFun (unitCube 2) u := hu
  change 0 < ∫ x in unitCube 2, gradSq u x at hpos
  change 5 * Real.pi ^ 2 ≤ (∫ x in unitCube 2, (laplacian u x) ^ 2) / (∫ x in unitCube 2, gradSq u x)
  rw [hu'.integral_gradSq_on_eq hmeas] at hpos
  rw [hu'.integral_laplacian_sq_on_eq hmeas, hu'.integral_gradSq_on_eq hmeas,
    le_div_iff₀ hpos, integral_laplacian_sq hu']
  have hgrad : ∫ x, gradSq u x =
      (∫ x, (partialDeriv 0 u x) ^ 2) + (∫ x, (partialDeriv 1 u x) ^ 2) := by
    simp only [gradSq, Fin.sum_univ_two]
    exact integral_add (hu'.partialDeriv 0).integrable_sq (hu'.partialDeriv 1).integrable_sq
  rw [hgrad]
  simp only [Fin.sum_univ_two]
  have h00 := buckling_1d hu' 0
  have h11 := buckling_1d hu' 1
  have h01 := poincare_mixed_sq hu' (0 : Fin 2) (1 : Fin 2)
  have h10 := poincare_mixed_sq hu' (1 : Fin 2) (0 : Fin 2)
  linarith

lemma clampedPlate3D_unit_ge : 21 * Real.pi ^ 4 ≤ clampedPlate3D 1 1 1 := by
  rw [clampedPlate3D_unit_eq]
  refine le_csInf (clampedPlateEigenvalue_set_nonempty (fun _ => zero_lt_one)) ?_
  rintro r ⟨u, hu, hpos, rfl⟩
  have hmeas : MeasurableSet (unitCube 3) := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hu' : IsTestFun (unitCube 3) u := hu
  change 0 < ∫ x in unitCube 3, (u x) ^ 2 at hpos
  change 21 * Real.pi ^ 4 ≤ (∫ x in unitCube 3, (laplacian u x) ^ 2) / (∫ x in unitCube 3, (u x) ^ 2)
  rw [hu'.integral_sq_on_eq hmeas] at hpos
  rw [hu'.integral_laplacian_sq_on_eq hmeas, hu'.integral_sq_on_eq hmeas,
    le_div_iff₀ hpos, integral_laplacian_sq hu']
  simp only [Fin.sum_univ_three]
  have h00 := beam_1d hu' 0
  have h11 := beam_1d hu' 1
  have h22 := beam_1d hu' 2
  have h01 := poincare_mixed_u hu' (0 : Fin 3) (1 : Fin 3)
  have h10 := poincare_mixed_u hu' (1 : Fin 3) (0 : Fin 3)
  have h02 := poincare_mixed_u hu' (0 : Fin 3) (2 : Fin 3)
  have h20 := poincare_mixed_u hu' (2 : Fin 3) (0 : Fin 3)
  have h12 := poincare_mixed_u hu' (1 : Fin 3) (2 : Fin 3)
  have h21 := poincare_mixed_u hu' (2 : Fin 3) (1 : Fin 3)
  linarith

lemma clampedPlate2D_unit_le : clampedPlate2D 1 1 ≤ (128 / 9 : ℝ) * Real.pi ^ 4 := by
  rw [clampedPlate2D_unit_eq]
  have hbound : ∀ L : ℝ, 1 / 2 < L → L < 1 →
      clampedPlateEigenvalue (fun _ : Fin 2 => 1) ≤ (128 / 9 : ℝ) * Real.pi ^ 4 / L ^ 4 := by
    intro L hLhalf hL1
    have hL0 : 0 < L := by linarith
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    let C0 : ℝ := 32 * Real.pi ^ 4 / L ^ 2
    have hC0_pos : 0 < C0 := by positivity
    let η : ℝ := min (L / 16) (δ * (9 / 4 : ℝ) * L ^ 2 / (32 * C0 + 1))
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    have hη_small : η ≤ L / 16 := min_le_left _ _
    have hη_δ : η ≤ δ * (9 / 4 : ℝ) * L ^ 2 / (32 * C0 + 1) := min_le_right _ _
    obtain ⟨h, hs, hc, ht, hI0_ge, hI0_le, _, hI1_le, hI2_le⟩ :=
      exists_mollified_profile1d hL0 hL1 hη_pos
    let I0 := ∫ t : ℝ, (h t) ^ 2
    let I1 := ∫ t : ℝ, (deriv h t) ^ 2
    let I2 := ∫ t : ℝ, (deriv (deriv h) t) ^ 2
    have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ => sq_nonneg _
    have hI1_nn : 0 ≤ I1 := integral_nonneg fun _ => sq_nonneg _
    change (3 / 2 : ℝ) * L - 4 * η ≤ I0 at hI0_ge
    change I0 ≤ (3 / 2 : ℝ) * L at hI0_le
    change I1 ≤ 2 * Real.pi ^ 2 / L at hI1_le
    change I2 ≤ 8 * Real.pi ^ 4 / L ^ 3 at hI2_le
    have hI0_lb : (5 / 4 : ℝ) * L ≤ I0 := by linarith only [hI0_ge, hη_small]
    have hI0_pos : 0 < I0 := by linarith only [hI0_lb, hL0]
    have hu : IsTestFun (unitCube 2) (tensorFun h) := isTestFun_tensorFun hs hc ht
    have hden_eq : ∫ x : Fin 2 → ℝ, (tensorFun h x) ^ 2 = I0 ^ 2 := integral_tensorFun_sq h
    have hnum_eq : ∫ x : Fin 2 → ℝ, (laplacian (tensorFun h) x) ^ 2 =
        2 * I2 * I0 + 2 * I1 ^ 2 := by
      rw [integral_laplacian_sq hu]
      simp only [Fin.sum_univ_two]
      rw [integral_secondPartial_diag_tensorFun_sq hs 0,
        integral_secondPartial_diag_tensorFun_sq hs 1,
        integral_secondPartial_offdiag_tensorFun_sq hs (by decide : (0 : Fin 2) ≠ 1),
        integral_secondPartial_offdiag_tensorFun_sq hs (by decide : (1 : Fin 2) ≠ 0)]
      norm_num [I0, I1, I2]
      ring
    have hnum_le : 2 * I2 * I0 + 2 * I1 ^ 2 ≤ C0 := by
      have h1 : 2 * I2 * I0 ≤ 2 * (8 * Real.pi ^ 4 / L ^ 3) * ((3 / 2 : ℝ) * L) := by
        have := mul_le_mul hI2_le hI0_le hI0_nn (by positivity)
        linarith only [this]
      have h2 : 2 * I1 ^ 2 ≤ 2 * (2 * Real.pi ^ 2 / L) ^ 2 := by
        nlinarith [hI1_nn, hI1_le]
      have hsum_eq : 2 * (8 * Real.pi ^ 4 / L ^ 3) * ((3 / 2 : ℝ) * L) +
          2 * (2 * Real.pi ^ 2 / L) ^ 2 = C0 := by
        simp only [C0]; field_simp [ne_of_gt hL0]; ring
      linarith only [h1, h2, hsum_eq]
    have hden_ge : (9 / 4 : ℝ) * L ^ 2 - 12 * L * η ≤ I0 ^ 2 := by
      have h1 : ((3 / 2 : ℝ) * L - 4 * η) ^ 2 ≤ I0 ^ 2 := by
        have hpos' : 0 ≤ (3 / 2 : ℝ) * L - 4 * η := by linarith only [hη_small, hL0]
        nlinarith [hI0_ge, hpos']
      nlinarith [h1, sq_nonneg η]
    have hbase := clampedPlateEigenvalue_le_of_unitCube hu (by rw [hden_eq]; exact sq_pos_of_pos hI0_pos)
    rw [hnum_eq, hden_eq] at hbase
    have hratio_eq : C0 / ((9 / 4 : ℝ) * L ^ 2) = (128 / 9 : ℝ) * Real.pi ^ 4 / L ^ 4 := by
      simp only [C0]; field_simp [ne_of_gt hL0]; ring
    have hdiff : C0 / I0 ^ 2 ≤ C0 / ((9 / 4 : ℝ) * L ^ 2) + δ := by
      have hA_pos : 0 < I0 ^ 2 := sq_pos_of_pos hI0_pos
      have hB_pos : 0 < (9 / 4 : ℝ) * L ^ 2 := by positivity
      have hI0sq_lb : (25 / 16 : ℝ) * L ^ 2 ≤ I0 ^ 2 := by nlinarith [hI0_lb, hL0]
      have hsub : C0 / I0 ^ 2 - C0 / ((9 / 4 : ℝ) * L ^ 2) =
          C0 * ((9 / 4 : ℝ) * L ^ 2 - I0 ^ 2) / (I0 ^ 2 * ((9 / 4 : ℝ) * L ^ 2)) := by
        field_simp [ne_of_gt hA_pos, ne_of_gt hB_pos]
      have hnum_diff : C0 * ((9 / 4 : ℝ) * L ^ 2 - I0 ^ 2) ≤ C0 * (12 * L * η) :=
        mul_le_mul_of_nonneg_left (by linarith only [hden_ge]) (le_of_lt hC0_pos)
      have hden_prod : (25 / 16 : ℝ) * L ^ 2 * ((9 / 4 : ℝ) * L ^ 2) ≤ I0 ^ 2 * ((9 / 4 : ℝ) * L ^ 2) :=
        mul_le_mul_of_nonneg_right hI0sq_lb (le_of_lt hB_pos)
      have hstep : C0 * ((9 / 4 : ℝ) * L ^ 2 - I0 ^ 2) ≤ δ * (I0 ^ 2 * ((9 / 4 : ℝ) * L ^ 2)) := by
        have h1 : η * (32 * C0 + 1) ≤ δ * (9 / 4 : ℝ) * L ^ 2 :=
          (le_div_iff₀ (by positivity : 0 < 32 * C0 + 1)).mp hη_δ
        have h2a : (25 / 32 : ℝ) * (δ * (9 / 4 : ℝ) * L ^ 2) ≤
            δ * ((25 / 16 : ℝ) * L * ((9 / 4 : ℝ) * L ^ 2)) := by
          have hpos' : 0 ≤ δ * ((9 / 4 : ℝ) * L ^ 2) := by positivity
          nlinarith [hLhalf, hpos']
        have h2b : (25 / 32 : ℝ) * (η * (32 * C0 + 1)) ≤ (25 / 32 : ℝ) * (δ * (9 / 4 : ℝ) * L ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
        have h2 : 12 * C0 * η ≤ δ * ((25 / 16 : ℝ) * L * ((9 / 4 : ℝ) * L ^ 2)) := by
          have hCη : 0 < C0 * η := mul_pos hC0_pos hη_pos
          linarith only [h2a, h2b, hCη, hη_pos]
        have h3 : C0 * (12 * L * η) ≤ δ * ((25 / 16 : ℝ) * L ^ 2 * ((9 / 4 : ℝ) * L ^ 2)) := by
          have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt hL0)
          linarith only [hmul,
            show L * (12 * C0 * η) = C0 * (12 * L * η) by ring,
            show L * (δ * ((25 / 16 : ℝ) * L * ((9 / 4 : ℝ) * L ^ 2))) =
              δ * ((25 / 16 : ℝ) * L ^ 2 * ((9 / 4 : ℝ) * L ^ 2)) by ring]
        nlinarith [hnum_diff, hden_prod, h3, hδ]
      have hdiv_le : C0 * ((9 / 4 : ℝ) * L ^ 2 - I0 ^ 2) / (I0 ^ 2 * ((9 / 4 : ℝ) * L ^ 2)) ≤ δ :=
        (div_le_iff₀ (mul_pos hA_pos hB_pos)).mpr hstep
      linarith only [hsub, hdiv_le]
    have hmon : (2 * I2 * I0 + 2 * I1 ^ 2) / I0 ^ 2 ≤ C0 / I0 ^ 2 :=
      div_le_div_of_nonneg_right hnum_le (sq_nonneg I0)
    linarith only [hbase, hmon, hdiff, hratio_eq]
  have hLim : Tendsto (fun n : ℕ => (128 / 9 : ℝ) * Real.pi ^ 4 / (1 - (n + 3 : ℝ)⁻¹) ^ 4)
      atTop (𝓝 ((128 / 9 : ℝ) * Real.pi ^ 4)) := by
    have hL : Tendsto (fun n : ℕ => (1 : ℝ) - (n + 3 : ℝ)⁻¹) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have hpow : Tendsto (fun n : ℕ => ((1 : ℝ) - (n + 3 : ℝ)⁻¹) ^ 4) atTop (𝓝 1) := by
      simpa using hL.pow 4
    have hdiv := (tendsto_const_nhds (x := (128 / 9 : ℝ) * Real.pi ^ 4)).div hpow one_ne_zero
    simpa only [Pi.div_def, div_one] using hdiv
  refine ge_of_tendsto hLim (Eventually.of_forall fun n => ?_)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hinv_pos : 0 < ((n : ℝ) + 3)⁻¹ := inv_pos.mpr (by linarith)
  have hinv_le : ((n : ℝ) + 3)⁻¹ ≤ 1 / 3 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 3) hn3
    linarith
  exact hbound (1 - ((n : ℝ) + 3)⁻¹) (by linarith) (by linarith)

lemma clampedBuckling2D_unit_le : clampedBuckling2D 1 1 ≤ (16 / 3 : ℝ) * Real.pi ^ 2 := by
  rw [clampedBuckling2D_unit_eq]
  have hbound : ∀ L : ℝ, 1 / 2 < L → L < 1 →
      clampedBucklingEigenvalue (fun _ : Fin 2 => 1) ≤ (16 / 3 : ℝ) * Real.pi ^ 2 / L ^ 2 := by
    intro L hLhalf hL1
    have hL0 : 0 < L := by linarith
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    let C0 : ℝ := 32 * Real.pi ^ 4 / L ^ 2
    have hC0_pos : 0 < C0 := by positivity
    let K : ℝ := 28 * Real.pi ^ 2 / L
    have hK_pos : 0 < K := by positivity
    let η : ℝ := min (L / 16) (min (Real.pi / 4) (δ * (15 * Real.pi ^ 4) / (C0 * K + 1)))
    have hη_pos : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hη_L : η ≤ L / 16 := min_le_left _ _
    have hη_pi : η ≤ Real.pi / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hη_δ : η ≤ δ * (15 * Real.pi ^ 4) / (C0 * K + 1) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    obtain ⟨h, hs, hc, ht, hI0_ge, hI0_le, hI1_ge, hI1_le, hI2_le⟩ :=
      exists_mollified_profile1d hL0 hL1 hη_pos
    let I0 := ∫ t : ℝ, (h t) ^ 2
    let I1 := ∫ t : ℝ, (deriv h t) ^ 2
    let I2 := ∫ t : ℝ, (deriv (deriv h) t) ^ 2
    have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ => sq_nonneg _
    have hI1_nn : 0 ≤ I1 := integral_nonneg fun _ => sq_nonneg _
    change (3 / 2 : ℝ) * L - 4 * η ≤ I0 at hI0_ge
    change I0 ≤ (3 / 2 : ℝ) * L at hI0_le
    change 2 * Real.pi ^ 2 / L - (4 * Real.pi / L) * η ≤ I1 at hI1_ge
    change I1 ≤ 2 * Real.pi ^ 2 / L at hI1_le
    change I2 ≤ 8 * Real.pi ^ 4 / L ^ 3 at hI2_le
    have hI0_lb : (5 / 4 : ℝ) * L ≤ I0 := by linarith only [hI0_ge, hη_L]
    have hI1_lb : Real.pi ^ 2 / L ≤ I1 := by
      have h1 : 4 * Real.pi * η ≤ Real.pi ^ 2 := by nlinarith [Real.pi_pos, hη_pi]
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hL0)
      have h3 : (4 * Real.pi / L) * η = 4 * Real.pi * η / L := by ring
      have h4 : 2 * Real.pi ^ 2 / L - Real.pi ^ 2 / L = Real.pi ^ 2 / L := by ring
      linarith only [hI1_ge, h2, h3, h4]
    have hI0_pos : 0 < I0 := by linarith only [hI0_lb, hL0]
    have hI1_pos : 0 < I1 := lt_of_lt_of_le (by positivity) hI1_lb
    have hu : IsTestFun (unitCube 2) (tensorFun h) := isTestFun_tensorFun hs hc ht
    have hden_eq : ∫ x : Fin 2 → ℝ, gradSq (tensorFun h) x = 2 * I1 * I0 := by
      simp only [gradSq, Fin.sum_univ_two]
      rw [integral_add (hu.partialDeriv 0).integrable_sq (hu.partialDeriv 1).integrable_sq,
        integral_partialDeriv_tensorFun_sq (hs.differentiable (by simp)) 0,
        integral_partialDeriv_tensorFun_sq (hs.differentiable (by simp)) 1]
      norm_num [I0, I1]
      ring
    have hnum_eq : ∫ x : Fin 2 → ℝ, (laplacian (tensorFun h) x) ^ 2 =
        2 * I2 * I0 + 2 * I1 ^ 2 := by
      rw [integral_laplacian_sq hu]
      simp only [Fin.sum_univ_two]
      rw [integral_secondPartial_diag_tensorFun_sq hs 0,
        integral_secondPartial_diag_tensorFun_sq hs 1,
        integral_secondPartial_offdiag_tensorFun_sq hs (by decide : (0 : Fin 2) ≠ 1),
        integral_secondPartial_offdiag_tensorFun_sq hs (by decide : (1 : Fin 2) ≠ 0)]
      norm_num [I0, I1, I2]
      ring
    have hnum_le : 2 * I2 * I0 + 2 * I1 ^ 2 ≤ C0 := by
      have h1 : 2 * I2 * I0 ≤ 2 * (8 * Real.pi ^ 4 / L ^ 3) * ((3 / 2 : ℝ) * L) := by
        have := mul_le_mul hI2_le hI0_le hI0_nn (by positivity)
        linarith only [this]
      have h2 : 2 * I1 ^ 2 ≤ 2 * (2 * Real.pi ^ 2 / L) ^ 2 := by
        nlinarith [hI1_nn, hI1_le]
      have hsum_eq : 2 * (8 * Real.pi ^ 4 / L ^ 3) * ((3 / 2 : ℝ) * L) +
          2 * (2 * Real.pi ^ 2 / L) ^ 2 = C0 := by
        simp only [C0]; field_simp [ne_of_gt hL0]; ring
      linarith only [h1, h2, hsum_eq]
    have hden_lb : (5 / 2 : ℝ) * Real.pi ^ 2 ≤ 2 * I1 * I0 := by
      have h1 : (Real.pi ^ 2 / L) * ((5 / 4 : ℝ) * L) ≤ I1 * I0 :=
        mul_le_mul hI1_lb hI0_lb (by positivity) (by positivity)
      have h2 : (Real.pi ^ 2 / L) * ((5 / 4 : ℝ) * L) = (5 / 4 : ℝ) * Real.pi ^ 2 := by
        field_simp [ne_of_gt hL0]
      linarith only [h1, h2]
    have hden_ge : 6 * Real.pi ^ 2 - K * η ≤ 2 * I1 * I0 := by
      have hprod := mul_le_mul hI1_ge hI0_ge
        (by linarith only [hη_L, hL0] : 0 ≤ (3 / 2 : ℝ) * L - 4 * η) (by positivity : 0 ≤ I1)
      have hexp : 2 * ((2 * Real.pi ^ 2 / L - (4 * Real.pi / L) * η) * ((3 / 2 : ℝ) * L - 4 * η)) =
          6 * Real.pi ^ 2 - (16 * Real.pi ^ 2 / L + 12 * Real.pi) * η + (32 * Real.pi / L) * η ^ 2 := by
        field_simp [ne_of_gt hL0]; ring
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have h1' : 12 * Real.pi ≤ 12 * Real.pi ^ 2 / L := by
        rw [le_div_iff₀ hL0]; nlinarith [Real.pi_pos, hL1, hpi]
      have h2' : 16 * Real.pi ^ 2 / L + 12 * Real.pi ≤ K := by
        simp only [K]
        linarith only [h1', show 16 * Real.pi ^ 2 / L + 12 * Real.pi ^ 2 / L = 28 * Real.pi ^ 2 / L by ring]
      have h3' := mul_le_mul_of_nonneg_right h2' (le_of_lt hη_pos)
      have hpos_sq : 0 ≤ (32 * Real.pi / L) * η ^ 2 := by positivity
      linarith only [hprod, hexp, h3', hpos_sq]
    have hbase := clampedBucklingEigenvalue_le_of_unitCube hu (by rw [hden_eq]; positivity)
    rw [hnum_eq, hden_eq] at hbase
    have hratio_eq : C0 / (6 * Real.pi ^ 2) = (16 / 3 : ℝ) * Real.pi ^ 2 / L ^ 2 := by
      simp only [C0]; field_simp [ne_of_gt hL0, ne_of_gt Real.pi_pos]; ring
    have hdiff : C0 / (2 * I1 * I0) ≤ C0 / (6 * Real.pi ^ 2) + δ := by
      have hA_pos : 0 < 2 * I1 * I0 := by positivity
      have hB_pos : 0 < 6 * Real.pi ^ 2 := by positivity
      have hsub : C0 / (2 * I1 * I0) - C0 / (6 * Real.pi ^ 2) =
          C0 * (6 * Real.pi ^ 2 - 2 * I1 * I0) / ((2 * I1 * I0) * (6 * Real.pi ^ 2)) := by
        field_simp [ne_of_gt hA_pos, ne_of_gt hB_pos]
      have hnum_diff : C0 * (6 * Real.pi ^ 2 - 2 * I1 * I0) ≤ C0 * (K * η) :=
        mul_le_mul_of_nonneg_left (by linarith only [hden_ge]) (le_of_lt hC0_pos)
      have hden_prod : 15 * Real.pi ^ 4 ≤ (2 * I1 * I0) * (6 * Real.pi ^ 2) := by
        nlinarith [hden_lb, hB_pos]
      have hstep1 : η * (C0 * K + 1) ≤ δ * (15 * Real.pi ^ 4) :=
        (le_div_iff₀ (by positivity : 0 < C0 * K + 1)).mp hη_δ
      have hstep : C0 * (6 * Real.pi ^ 2 - 2 * I1 * I0) ≤ δ * ((2 * I1 * I0) * (6 * Real.pi ^ 2)) := by
        nlinarith [hnum_diff, hden_prod, hstep1, hη_pos, hδ]
      have hdiv_le : C0 * (6 * Real.pi ^ 2 - 2 * I1 * I0) / ((2 * I1 * I0) * (6 * Real.pi ^ 2)) ≤ δ :=
        (div_le_iff₀ (mul_pos hA_pos hB_pos)).mpr hstep
      linarith only [hsub, hdiv_le]
    have hmon : (2 * I2 * I0 + 2 * I1 ^ 2) / (2 * I1 * I0) ≤ C0 / (2 * I1 * I0) :=
      div_le_div_of_nonneg_right hnum_le (by positivity)
    linarith only [hbase, hmon, hdiff, hratio_eq]
  have hLim : Tendsto (fun n : ℕ => (16 / 3 : ℝ) * Real.pi ^ 2 / (1 - (n + 3 : ℝ)⁻¹) ^ 2)
      atTop (𝓝 ((16 / 3 : ℝ) * Real.pi ^ 2)) := by
    have hL : Tendsto (fun n : ℕ => (1 : ℝ) - (n + 3 : ℝ)⁻¹) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have hpow : Tendsto (fun n : ℕ => ((1 : ℝ) - (n + 3 : ℝ)⁻¹) ^ 2) atTop (𝓝 1) := by
      simpa using hL.pow 2
    have hdiv := (tendsto_const_nhds (x := (16 / 3 : ℝ) * Real.pi ^ 2)).div hpow one_ne_zero
    simpa only [Pi.div_def, div_one] using hdiv
  refine ge_of_tendsto hLim (Eventually.of_forall fun n => ?_)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hinv_pos : 0 < ((n : ℝ) + 3)⁻¹ := inv_pos.mpr (by linarith)
  have hinv_le : ((n : ℝ) + 3)⁻¹ ≤ 1 / 3 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 3) hn3
    linarith
  exact hbound (1 - ((n : ℝ) + 3)⁻¹) (by linarith) (by linarith)

lemma clampedPlate3D_unit_le : clampedPlate3D 1 1 1 ≤ (80 / 3 : ℝ) * Real.pi ^ 4 := by
  rw [clampedPlate3D_unit_eq]
  have hbound : ∀ L : ℝ, 1 / 2 < L → L < 1 →
      clampedPlateEigenvalue (fun _ : Fin 3 => 1) ≤ (80 / 3 : ℝ) * Real.pi ^ 4 / L ^ 4 := by
    intro L hLhalf hL1
    have hL0 : 0 < L := by linarith
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    let C0 : ℝ := 90 * Real.pi ^ 4 / L
    have hC0_pos : 0 < C0 := by positivity
    let η : ℝ := min (L / 16) (δ / (128 * C0 + 1))
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    have hη_small : η ≤ L / 16 := min_le_left _ _
    have hη_δ : η ≤ δ / (128 * C0 + 1) := min_le_right _ _
    obtain ⟨h, hs, hc, ht, hI0_ge, hI0_le, _, hI1_le, hI2_le⟩ :=
      exists_mollified_profile1d hL0 hL1 hη_pos
    let I0 := ∫ t : ℝ, (h t) ^ 2
    let I1 := ∫ t : ℝ, (deriv h t) ^ 2
    let I2 := ∫ t : ℝ, (deriv (deriv h) t) ^ 2
    have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ => sq_nonneg _
    have hI1_nn : 0 ≤ I1 := integral_nonneg fun _ => sq_nonneg _
    change (3 / 2 : ℝ) * L - 4 * η ≤ I0 at hI0_ge
    change I0 ≤ (3 / 2 : ℝ) * L at hI0_le
    change I1 ≤ 2 * Real.pi ^ 2 / L at hI1_le
    change I2 ≤ 8 * Real.pi ^ 4 / L ^ 3 at hI2_le
    have hI0_lb : L ≤ I0 := by linarith only [hI0_ge, hη_small, hL0]
    have hI0_pos : 0 < I0 := by linarith only [hI0_lb, hL0]
    have hu : IsTestFun (unitCube 3) (tensorFun h) := isTestFun_tensorFun hs hc ht
    have hden_eq : ∫ x : Fin 3 → ℝ, (tensorFun h x) ^ 2 = I0 ^ 3 := integral_tensorFun_sq h
    have hnum_eq : ∫ x : Fin 3 → ℝ, (laplacian (tensorFun h) x) ^ 2 =
        3 * I2 * I0 ^ 2 + 6 * I1 ^ 2 * I0 := by
      rw [integral_laplacian_sq hu]
      simp only [Fin.sum_univ_three]
      rw [integral_secondPartial_diag_tensorFun_sq hs 0,
        integral_secondPartial_diag_tensorFun_sq hs 1,
        integral_secondPartial_diag_tensorFun_sq hs 2,
        integral_secondPartial_offdiag_tensorFun_sq hs (by decide : (0 : Fin 3) ≠ 1),
        integral_secondPartial_offdiag_tensorFun_sq hs (by decide : (1 : Fin 3) ≠ 0),
        integral_secondPartial_offdiag_tensorFun_sq hs (by decide : (0 : Fin 3) ≠ 2),
        integral_secondPartial_offdiag_tensorFun_sq hs (by decide : (2 : Fin 3) ≠ 0),
        integral_secondPartial_offdiag_tensorFun_sq hs (by decide : (1 : Fin 3) ≠ 2),
        integral_secondPartial_offdiag_tensorFun_sq hs (by decide : (2 : Fin 3) ≠ 1)]
      norm_num [I0, I1, I2]
      ring
    have hnum_le : 3 * I2 * I0 ^ 2 + 6 * I1 ^ 2 * I0 ≤ C0 := by
      have hI0sq : I0 ^ 2 ≤ ((3 / 2 : ℝ) * L) ^ 2 := by nlinarith [hI0_nn, hI0_le]
      have hI1sq : I1 ^ 2 ≤ (2 * Real.pi ^ 2 / L) ^ 2 := by nlinarith [hI1_nn, hI1_le]
      have h1 : 3 * I2 * I0 ^ 2 ≤ 3 * (8 * Real.pi ^ 4 / L ^ 3) * ((3 / 2 : ℝ) * L) ^ 2 := by
        have := mul_le_mul hI2_le hI0sq (sq_nonneg I0) (by positivity)
        linarith only [this]
      have h2 : 6 * I1 ^ 2 * I0 ≤ 6 * (2 * Real.pi ^ 2 / L) ^ 2 * ((3 / 2 : ℝ) * L) := by
        have := mul_le_mul hI1sq hI0_le hI0_nn (by positivity)
        linarith only [this]
      have hsum_eq : 3 * (8 * Real.pi ^ 4 / L ^ 3) * ((3 / 2 : ℝ) * L) ^ 2 +
          6 * (2 * Real.pi ^ 2 / L) ^ 2 * ((3 / 2 : ℝ) * L) = C0 := by
        simp only [C0]; field_simp [ne_of_gt hL0]; ring
      linarith only [h1, h2, hsum_eq]
    have hden_ge : (27 / 8 : ℝ) * L ^ 3 - 27 * L ^ 2 * η ≤ I0 ^ 3 := by
      have hbase_nn : 0 ≤ (3 / 2 : ℝ) * L - 4 * η := by linarith only [hη_small, hL0]
      have hcub : ((3 / 2 : ℝ) * L - 4 * η) ^ 3 ≤ I0 ^ 3 := pow_le_pow_left₀ hbase_nn hI0_ge 3
      have hexp : ((3 / 2 : ℝ) * L - 4 * η) ^ 3 =
          (27 / 8 : ℝ) * L ^ 3 - 27 * L ^ 2 * η + 8 * η ^ 2 * (9 * L - 8 * η) := by ring
      have hrem : 0 ≤ 8 * η ^ 2 * (9 * L - 8 * η) :=
        mul_nonneg (by positivity) (by linarith only [hη_small, hL0])
      linarith only [hcub, hexp, hrem]
    have hbase := clampedPlateEigenvalue_le_of_unitCube hu (by rw [hden_eq]; exact pow_pos hI0_pos 3)
    rw [hnum_eq, hden_eq] at hbase
    have hratio_eq : C0 / ((27 / 8 : ℝ) * L ^ 3) = (80 / 3 : ℝ) * Real.pi ^ 4 / L ^ 4 := by
      simp only [C0]; field_simp [ne_of_gt hL0]; ring
    have hdiff : C0 / I0 ^ 3 ≤ C0 / ((27 / 8 : ℝ) * L ^ 3) + δ := by
      have hA_pos : 0 < I0 ^ 3 := pow_pos hI0_pos 3
      have hB_pos : 0 < (27 / 8 : ℝ) * L ^ 3 := by positivity
      have hsub : C0 / I0 ^ 3 - C0 / ((27 / 8 : ℝ) * L ^ 3) =
          C0 * ((27 / 8 : ℝ) * L ^ 3 - I0 ^ 3) / (I0 ^ 3 * ((27 / 8 : ℝ) * L ^ 3)) := by
        field_simp [ne_of_gt hA_pos, ne_of_gt hB_pos]
      have hnum_diff : C0 * ((27 / 8 : ℝ) * L ^ 3 - I0 ^ 3) ≤ C0 * (27 * L ^ 2 * η) :=
        mul_le_mul_of_nonneg_left (by linarith only [hden_ge]) (le_of_lt hC0_pos)
      have hI0cub_lb : L ^ 3 ≤ I0 ^ 3 := pow_le_pow_left₀ (le_of_lt hL0) hI0_lb 3
      have hden_prod : L ^ 3 * ((27 / 8 : ℝ) * L ^ 3) ≤ I0 ^ 3 * ((27 / 8 : ℝ) * L ^ 3) :=
        mul_le_mul_of_nonneg_right hI0cub_lb (le_of_lt hB_pos)
      have hstep1 : η * (128 * C0 + 1) ≤ δ :=
        (le_div_iff₀ (by positivity : 0 < 128 * C0 + 1)).mp hη_δ
      have hL4_lb : (1 / 16 : ℝ) ≤ L ^ 4 := by
        have h1 : (1 / 4 : ℝ) ≤ L ^ 2 := by nlinarith [hLhalf]
        nlinarith [h1]
      have hstep : C0 * ((27 / 8 : ℝ) * L ^ 3 - I0 ^ 3) ≤ δ * (I0 ^ 3 * ((27 / 8 : ℝ) * L ^ 3)) := by
        have h1 : 8 * C0 * η ≤ δ * L ^ 4 := by nlinarith [hstep1, hL4_lb, hC0_pos, hη_pos, hδ]
        have h2 : C0 * (27 * L ^ 2 * η) ≤ δ * (L ^ 3 * ((27 / 8 : ℝ) * L ^ 3)) := by
          have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (27 / 8 : ℝ) * L ^ 2)
          linarith only [hmul,
            show 8 * C0 * η * ((27 / 8 : ℝ) * L ^ 2) = C0 * (27 * L ^ 2 * η) by ring,
            show δ * L ^ 4 * ((27 / 8 : ℝ) * L ^ 2) = δ * (L ^ 3 * ((27 / 8 : ℝ) * L ^ 3)) by ring]
        nlinarith [hnum_diff, hden_prod, h2, hδ]
      have hdiv_le : C0 * ((27 / 8 : ℝ) * L ^ 3 - I0 ^ 3) / (I0 ^ 3 * ((27 / 8 : ℝ) * L ^ 3)) ≤ δ :=
        (div_le_iff₀ (mul_pos hA_pos hB_pos)).mpr hstep
      linarith only [hsub, hdiv_le]
    have hmon : (3 * I2 * I0 ^ 2 + 6 * I1 ^ 2 * I0) / I0 ^ 3 ≤ C0 / I0 ^ 3 :=
      div_le_div_of_nonneg_right hnum_le (pow_nonneg hI0_nn 3)
    linarith only [hbase, hmon, hdiff, hratio_eq]
  have hLim : Tendsto (fun n : ℕ => (80 / 3 : ℝ) * Real.pi ^ 4 / (1 - (n + 3 : ℝ)⁻¹) ^ 4)
      atTop (𝓝 ((80 / 3 : ℝ) * Real.pi ^ 4)) := by
    have hL : Tendsto (fun n : ℕ => (1 : ℝ) - (n + 3 : ℝ)⁻¹) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have hpow : Tendsto (fun n : ℕ => ((1 : ℝ) - (n + 3 : ℝ)⁻¹) ^ 4) atTop (𝓝 1) := by
      simpa using hL.pow 4
    have hdiv := (tendsto_const_nhds (x := (80 / 3 : ℝ) * Real.pi ^ 4)).div hpow one_ne_zero
    simpa only [Pi.div_def, div_one] using hdiv
  refine ge_of_tendsto hLim (Eventually.of_forall fun n => ?_)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hinv_pos : 0 < ((n : ℝ) + 3)⁻¹ := inv_pos.mpr (by linarith)
  have hinv_le : ((n : ℝ) + 3)⁻¹ ≤ 1 / 3 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 3) hn3
    linarith
  exact hbound (1 - ((n : ℝ) + 3)⁻¹) (by linarith) (by linarith)

end ClampedPlate
