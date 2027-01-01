module

public import PearceyString.PearceyIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

@[expose] public section

set_option autoImplicit false
noncomputable section

open Complex Filter MeasureTheory Set Topology

namespace PearceyString

private lemma entire_exists_primitive {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ∃ G : ℂ → ℂ, ∀ z : ℂ, HasDerivAt G (F z) z := by
  let G : ℂ → ℂ := fun z => ∫ u in Ioc (0 : ℝ) 1, z * F ((u : ℂ) * z)
  refine ⟨G, fun z₀ => ?_⟩
  have hF' : Differentiable ℂ (deriv F) := fun z => ((hF.analyticAt z).deriv).differentiableAt
  have hcont_F : Continuous F := hF.continuous
  have hcont_F' : Continuous (deriv F) := hF'.continuous
  have hcomp_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.closedBall z₀ 1, ∀ u ∈ Icc (0 : ℝ) 1,
      ‖F ((u : ℂ) * z) + (u : ℂ) * z * deriv F ((u : ℂ) * z)‖ ≤ M := by
    let K : Set (ℂ × ℝ) := Metric.closedBall z₀ 1 ×ˢ Icc (0 : ℝ) 1
    have hK : IsCompact K := (isCompact_closedBall z₀ 1).prod isCompact_Icc
    have hcont : Continuous (fun p : ℂ × ℝ =>
        ‖F ((p.2 : ℂ) * p.1) + (p.2 : ℂ) * p.1 * deriv F ((p.2 : ℂ) * p.1)‖) := by
      fun_prop
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun z hz u hu => ?_⟩
    have hmem : (z, u) ∈ K := ⟨hz, hu⟩
    have hle := hM (z, u) hmem
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
    exact le_trans hle (le_max_left _ _)
  obtain ⟨M, _, hM⟩ := hcomp_bound
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (s := Metric.ball z₀ 1)
    (F := fun z u => z * F ((u : ℂ) * z))
    (F' := fun z u => F ((u : ℂ) * z) + (u : ℂ) * z * deriv F ((u : ℂ) * z))
    (bound := fun _ => M)
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z =>
      (by fun_prop : Continuous (fun u : ℝ => z * F ((u : ℂ) * z))).aestronglyMeasurable)
    ((by fun_prop : Continuous (fun u : ℝ => z₀ * F ((u : ℂ) * z₀))).integrableOn_Ioc)
    ((by fun_prop : Continuous (fun u : ℝ =>
      F ((u : ℂ) * z₀) + (u : ℂ) * z₀ * deriv F ((u : ℂ) * z₀))).aestronglyMeasurable)
    (by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with u hu z hz
      exact hM z (Metric.ball_subset_closedBall hz) u ⟨hu.1.le, hu.2⟩)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with u _ z _
      have h1 : HasDerivAt (fun w : ℂ => (u : ℂ) * w) (u : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul (u : ℂ)
      have h2 : HasDerivAt (fun w : ℂ => F ((u : ℂ) * w)) (deriv F ((u : ℂ) * z) * (u : ℂ)) z :=
        (hF ((u : ℂ) * z)).hasDerivAt.comp z h1
      have hmul : HasDerivAt (fun w : ℂ => w * F ((u : ℂ) * w))
          (1 * F ((u : ℂ) * z) + z * (deriv F ((u : ℂ) * z) * (u : ℂ))) z :=
        (hasDerivAt_id z).fun_mul h2
      convert hmul using 1
      ring)
  have hftc : (∫ u in Ioc (0 : ℝ) 1,
      F ((u : ℂ) * z₀) + (u : ℂ) * z₀ * deriv F ((u : ℂ) * z₀)) = F z₀ := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => (u : ℂ) * F ((u : ℂ) * z₀))
      (f' := fun u : ℝ => F ((u : ℂ) * z₀) + (u : ℂ) * z₀ * deriv F ((u : ℂ) * z₀))
      (fun u _ => by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * z₀) z₀ u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const z₀
        have h2 : HasDerivAt (fun t : ℝ => F ((t : ℂ) * z₀))
            (deriv F ((u : ℂ) * z₀) * z₀) u := by
          have hcomp := ((hF ((u : ℂ) * z₀)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u h1
          simpa [Function.comp_def, mul_comm] using hcomp
        have h3 : HasDerivAt (fun t : ℝ => (t : ℂ) * F ((t : ℂ) * z₀))
            (1 * F ((u : ℂ) * z₀) + (u : ℂ) * (deriv F ((u : ℂ) * z₀) * z₀)) u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).fun_mul h2
        convert h3 using 1
        ring)
      ((by fun_prop : Continuous (fun u : ℝ =>
        F ((u : ℂ) * z₀) + (u : ℂ) * z₀ * deriv F ((u : ℂ) * z₀))).intervalIntegrable 0 1)
    simpa using hval
  rw [hftc] at hparam
  exact hparam.2

private lemma integral_segment_eq_sub_primitive {F G : ℂ → ℂ}
    (hG : ∀ z : ℂ, HasDerivAt G (F z) z) (hF : Continuous F) (p q : ℂ) (a b : ℝ) :
    (∫ t : ℝ in a..b, q * F (p + (t : ℂ) * q)) = G (p + (b : ℂ) * q) - G (p + (a : ℂ) * q) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => G (p + (t : ℂ) * q))
    (fun t _ => ?_) ?_
  · have hlin : HasDerivAt (fun x : ℝ => p + (x : ℂ) * q) q t := by
      simpa using (hasDerivAt_const t p).fun_add ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const q)
    have hcomp := ((hG (p + (t : ℂ) * q)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
    simpa [Function.comp_def, mul_comm] using hcomp
  · exact (by fun_prop : Continuous (fun t : ℝ => q * F (p + (t : ℂ) * q))).intervalIntegrable a b

private lemma ray_split_at {f : ℝ → ℂ} (r₀ : ℝ)
    (hf_int : IntegrableOn f (Ioi (min 0 r₀))) :
    (∫ r in Ioi (0 : ℝ), f r) =
      (∫ r in (0 : ℝ)..r₀, f r) + (∫ r in Ioi (0 : ℝ), f (r₀ + r)) := by
  have hshift : (∫ r in Ioi (0 : ℝ), f (r₀ + r)) = ∫ r in Ioi r₀, f r := by
    have hm : MeasurableEmbedding (fun r : ℝ => r₀ + r) :=
      (Homeomorph.addLeft r₀).measurableEmbedding
    have hmap := hm.setIntegral_map (μ := volume) f (Ioi r₀)
    rw [(measurePreserving_add_left (volume : Measure ℝ) r₀).map_eq] at hmap
    have hpre : (fun r : ℝ => r₀ + r) ⁻¹' Ioi r₀ = Ioi (0 : ℝ) := by
      ext r
      simp only [mem_preimage, mem_Ioi]
      constructor <;> intro h <;> linarith
    rw [hpre] at hmap
    exact hmap.symm
  rw [hshift]
  rcases le_total 0 r₀ with hle | hle
  · have h0 : IntegrableOn f (Ioi (0 : ℝ)) := hf_int.mono_set (by
      rw [min_eq_left hle])
    have hr : IntegrableOn f (Ioi r₀) := h0.mono_set (Ioi_subset_Ioi hle)
    have hsplit : Ioi (0 : ℝ) = Ioc 0 r₀ ∪ Ioi r₀ := (Ioc_union_Ioi_eq_Ioi hle).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) r₀) (Ioi r₀) := Ioc_disjoint_Ioi_same
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
      (h0.mono_set Ioc_subset_Ioi_self) hr, intervalIntegral.integral_of_le hle]
  · have hr : IntegrableOn f (Ioi r₀) := hf_int.mono_set (by
      rw [min_eq_right hle])
    have h0 : IntegrableOn f (Ioi (0 : ℝ)) := hr.mono_set (Ioi_subset_Ioi hle)
    have hsplit : Ioi r₀ = Ioc r₀ 0 ∪ Ioi (0 : ℝ) := (Ioc_union_Ioi_eq_Ioi hle).symm
    have hdisj : Disjoint (Ioc r₀ (0 : ℝ)) (Ioi (0 : ℝ)) := Ioc_disjoint_Ioi_same
    have hunion : (∫ r in Ioi r₀, f r) = (∫ r in Ioc r₀ 0, f r) + (∫ r in Ioi (0 : ℝ), f r) := by
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
        (hr.mono_set Ioc_subset_Ioi_self) h0]
    rw [intervalIntegral.integral_of_ge hle]
    linear_combination -hunion

private def saddleAlpha (θ : ℝ) : ℝ := θ / 3 - 2 * Real.pi / 3

private def saddlePhi (θ : ℝ) : ℝ := saddleAlpha θ + 3 * Real.pi / 8

private def saddleW2 (θ : ℝ) : ℂ := exp ((saddleAlpha θ : ℂ) * I)

private def saddleD (θ : ℝ) : ℂ := exp (((-(3 * Real.pi / 4) - saddleAlpha θ : ℝ) : ℂ) * I)

private def saddleScale (Z : ℂ) : ℝ := (‖Z‖ / 4) ^ (1 / 3 : ℝ)

private def saddleDeltaPhi (T : ℝ) (Z u : ℂ) : ℂ :=
  (saddleScale Z : ℂ) ^ 4 * (I * (6 * saddleW2 (Complex.arg Z) ^ 2 * u ^ 2 +
    4 * saddleW2 (Complex.arg Z) * u ^ 3 + u ^ 4)) -
  I * (T : ℂ) * (saddleScale Z : ℂ) ^ 2 * (2 * saddleW2 (Complex.arg Z) * u + u ^ 2)

private def triangleMid (m : ℕ) (T : ℝ) (Z : ℂ) : ℂ :=
  ∫ t : ℝ in (-1 : ℝ)..1, saddleD (Complex.arg Z) * ((t : ℂ) * saddleD (Complex.arg Z)) ^ m *
    exp (saddleDeltaPhi T Z ((t : ℂ) * saddleD (Complex.arg Z)))

private def triangleRight (m : ℕ) (T : ℝ) (Z : ℂ) : ℂ :=
  ∫ r in Ioi (0 : ℝ), rayDir₂ * (saddleD (Complex.arg Z) + (r : ℂ) * rayDir₂) ^ m *
    exp (saddleDeltaPhi T Z (saddleD (Complex.arg Z) + (r : ℂ) * rayDir₂))

private def triangleLeft (m : ℕ) (T : ℝ) (Z : ℂ) : ℂ :=
  -∫ r in Ioi (0 : ℝ), rayDir₁ * (-saddleD (Complex.arg Z) + (r : ℂ) * rayDir₁) ^ m *
    exp (saddleDeltaPhi T Z (-saddleD (Complex.arg Z) + (r : ℂ) * rayDir₁))

private lemma saddle_geom (θ : ℝ) :
    ‖saddleW2 θ‖ = 1 ∧ ‖saddleD θ‖ = 1 ∧
    saddleW2 θ ^ 3 = exp ((θ : ℂ) * I) ∧
    I * saddleW2 θ ^ 2 * saddleD θ ^ 2 = -1 ∧
    saddleW2 θ + saddleD θ = ((2 * Real.cos (saddlePhi θ) : ℝ) : ℂ) * rayDir₂ ∧
    saddleW2 θ - saddleD θ = ((-(2 * Real.sin (saddlePhi θ)) : ℝ) : ℂ) * rayDir₁ ∧
    saddleW2 θ = rayDir₂ * exp ((saddlePhi θ : ℂ) * I) ∧
    I * rayDir₂ ^ 3 * rayDir₁ = I := by
  have hw2_eq : saddleW2 θ = rayDir₂ * exp ((saddlePhi θ : ℂ) * I) := by
    simp only [saddleW2, rayDir₂, ← exp_add]
    congr 1
    simp only [saddlePhi]
    push_cast
    ring
  have hd_eq : saddleD θ = rayDir₂ * exp (-((saddlePhi θ : ℂ) * I)) := by
    simp only [saddleD, rayDir₂, ← exp_add]
    congr 1
    simp only [saddlePhi]
    push_cast
    ring
  have hI_ray : I * rayDir₂ = -rayDir₁ := by
    simp only [rayDir₁, rayDir₂]
    have h1 : I * exp (((-(3 * Real.pi / 8) : ℝ) : ℂ) * I) =
        exp ((Real.pi : ℂ) / 2 * I) * exp (((-(3 * Real.pi / 8) : ℝ) : ℂ) * I) := by
      rw [exp_pi_div_two_mul_I]
    rw [h1, ← exp_add]
    have h2 : (Real.pi : ℂ) / 2 * I + ((-(3 * Real.pi / 8) : ℝ) : ℂ) * I =
        ((-(7 * Real.pi / 8) : ℝ) : ℂ) * I + (Real.pi : ℂ) * I := by
      push_cast
      ring
    rw [h2, exp_add, exp_pi_mul_I]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hw2_eq, ?_⟩
  · exact Complex.norm_exp_ofReal_mul_I _
  · exact Complex.norm_exp_ofReal_mul_I _
  · simp only [saddleW2, ← exp_natCast_mul]
    have h3 : ((3 : ℕ) : ℂ) * ((saddleAlpha θ : ℂ) * I) =
        (θ : ℂ) * I + ((-1 : ℤ) : ℂ) * (2 * Real.pi * I) := by
      simp only [saddleAlpha]
      push_cast
      ring
    rw [h3, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  · simp only [saddleW2, saddleD, ← exp_natCast_mul]
    have hI : I * exp (((2 : ℕ) : ℂ) * ((saddleAlpha θ : ℂ) * I)) *
        exp (((2 : ℕ) : ℂ) * (((-(3 * Real.pi / 4) - saddleAlpha θ : ℝ) : ℂ) * I)) =
        exp ((Real.pi : ℂ) / 2 * I) * exp (((2 : ℕ) : ℂ) * ((saddleAlpha θ : ℂ) * I)) *
        exp (((2 : ℕ) : ℂ) * (((-(3 * Real.pi / 4) - saddleAlpha θ : ℝ) : ℂ) * I)) := by
      rw [exp_pi_div_two_mul_I]
    rw [hI, ← exp_add, ← exp_add]
    have hsum : (Real.pi : ℂ) / 2 * I + ((2 : ℕ) : ℂ) * ((saddleAlpha θ : ℂ) * I) +
        ((2 : ℕ) : ℂ) * (((-(3 * Real.pi / 4) - saddleAlpha θ : ℝ) : ℂ) * I) =
        -((Real.pi : ℂ) * I) := by
      push_cast
      ring
    rw [hsum, exp_neg, exp_pi_mul_I]
    norm_num
  · rw [hw2_eq, hd_eq, ← mul_add]
    have hcos : exp ((saddlePhi θ : ℂ) * I) + exp (-((saddlePhi θ : ℂ) * I)) =
        ((2 * Real.cos (saddlePhi θ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
      have hneg : -(saddlePhi θ : ℂ) * I = -((saddlePhi θ : ℂ) * I) := by ring
      rw [hneg]
      ring
    rw [hcos, mul_comm]
  · rw [hw2_eq, hd_eq, ← mul_sub]
    have hsin : exp ((saddlePhi θ : ℂ) * I) - exp (-((saddlePhi θ : ℂ) * I)) =
        2 * I * (Real.sin (saddlePhi θ) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have hI2 : (2 : ℂ) * I ≠ 0 := by simp
      have hneg : -(saddlePhi θ : ℂ) * I = -((saddlePhi θ : ℂ) * I) := by ring
      rw [hneg]
      field_simp [hI2]
      rw [I_sq]
      ring
    rw [hsin]
    calc
      rayDir₂ * (2 * I * (Real.sin (saddlePhi θ) : ℂ)) =
          2 * (Real.sin (saddlePhi θ) : ℂ) * (I * rayDir₂) := by ring
      _ = 2 * (Real.sin (saddlePhi θ) : ℂ) * (-rayDir₁) := by rw [hI_ray]
      _ = ((-(2 * Real.sin (saddlePhi θ)) : ℝ) : ℂ) * rayDir₁ := by push_cast; ring
  · have hrel : rayDir₁ = -(I * rayDir₂) := by linear_combination hI_ray
    rw [hrel]
    calc
      I * rayDir₂ ^ 3 * -(I * rayDir₂) = -(I * (I * rayDir₂ ^ 4)) := by ring
      _ = -(I * (-1)) := by rw [mul_rayDir₂_pow_four]
      _ = I := by ring

private lemma middle_seg_re_le (θ t : ℝ) (ht : |t| ≤ 1) :
    let u : ℂ := (t : ℂ) * saddleD θ
    (I * (6 * saddleW2 θ ^ 2 * u ^ 2 + 4 * saddleW2 θ * u ^ 3 + u ^ 4)).re ≤ -t ^ 2 := by
  intro u
  obtain ⟨hw2, hd, _, hprod, _, _, _, _⟩ := saddle_geom θ
  have h1 : I * (6 * saddleW2 θ ^ 2 * u ^ 2) = ((-6 * t ^ 2 : ℝ) : ℂ) := by
    simp only [u]
    calc
      I * (6 * saddleW2 θ ^ 2 * ((t : ℂ) * saddleD θ) ^ 2) =
          6 * (t : ℂ) ^ 2 * (I * saddleW2 θ ^ 2 * saddleD θ ^ 2) := by ring
      _ = 6 * (t : ℂ) ^ 2 * (-1) := by rw [hprod]
      _ = ((-6 * t ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hsplit : I * (6 * saddleW2 θ ^ 2 * u ^ 2 + 4 * saddleW2 θ * u ^ 3 + u ^ 4) =
      ((-6 * t ^ 2 : ℝ) : ℂ) + I * (4 * saddleW2 θ * u ^ 3) + I * u ^ 4 := by
    rw [← h1]
    ring
  rw [hsplit, add_re, add_re, ofReal_re]
  have hu : ‖u‖ = |t| := by
    simp [u, hd]
  have hb3 : (I * (4 * saddleW2 θ * u ^ 3)).re ≤ 4 * |t| ^ 3 := by
    refine le_trans (Complex.re_le_norm _) ?_
    simp [hw2, hu]
  have hb4 : (I * u ^ 4).re ≤ |t| ^ 4 := by
    refine le_trans (Complex.re_le_norm _) ?_
    simp [hu]
  have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
  have h3le : |t| ^ 3 ≤ |t| ^ 2 := by
    have : 0 ≤ |t| := abs_nonneg t
    nlinarith
  have h4le : |t| ^ 4 ≤ |t| ^ 2 := by
    have : 0 ≤ |t| := abs_nonneg t
    nlinarith
  nlinarith

private lemma right_ray_re_le {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) Real.pi) {r : ℝ} (hr : 0 ≤ r) :
    let u : ℂ := saddleD θ + (r : ℂ) * rayDir₂
    (I * (6 * saddleW2 θ ^ 2 * u ^ 2 + 4 * saddleW2 θ * u ^ 3 + u ^ 4)).re ≤ -(1 + r ^ 4) := by
  intro u
  set φ : ℝ := saddlePhi θ
  obtain ⟨_, _, _, _, hadd, _, hw2_eq, _⟩ := saddle_geom θ
  set w : ℂ := saddleW2 θ + u
  have hw_eq : w = ((2 * Real.cos φ + r : ℝ) : ℂ) * rayDir₂ := by
    simp only [w, u, φ]
    calc
      saddleW2 θ + (saddleD θ + (r : ℂ) * rayDir₂) =
          (saddleW2 θ + saddleD θ) + (r : ℂ) * rayDir₂ := by ring
      _ = ((2 * Real.cos (saddlePhi θ) : ℝ) : ℂ) * rayDir₂ + (r : ℂ) * rayDir₂ := by rw [hadd]
      _ = ((2 * Real.cos (saddlePhi θ) + r : ℝ) : ℂ) * rayDir₂ := by push_cast; ring
  have hpoly_eq : I * (6 * saddleW2 θ ^ 2 * u ^ 2 + 4 * saddleW2 θ * u ^ 3 + u ^ 4) =
      I * w ^ 4 - 4 * I * saddleW2 θ ^ 3 * w + 3 * I * saddleW2 θ ^ 4 := by
    simp only [w]
    ring
  rw [hpoly_eq]
  have ht1 : I * w ^ 4 = -(((2 * Real.cos φ + r) ^ 4 : ℝ) : ℂ) := by
    rw [hw_eq, mul_pow]
    calc
      I * (((2 * Real.cos φ + r : ℝ) : ℂ) ^ 4 * rayDir₂ ^ 4) =
          ((2 * Real.cos φ + r : ℝ) : ℂ) ^ 4 * (I * rayDir₂ ^ 4) := by ring
      _ = ((2 * Real.cos φ + r : ℝ) : ℂ) ^ 4 * (-1) := by rw [mul_rayDir₂_pow_four]
      _ = -(((2 * Real.cos φ + r) ^ 4 : ℝ) : ℂ) := by push_cast; ring
  have ht2 : -4 * I * saddleW2 θ ^ 3 * w =
      ((4 * (2 * Real.cos φ + r) : ℝ) : ℂ) * exp (((3 * φ : ℝ) : ℂ) * I) := by
    rw [hw2_eq, hw_eq, mul_pow, ← exp_natCast_mul]
    have hmul : -4 * I * (rayDir₂ ^ 3 * exp (((3 : ℕ) : ℂ) * ((saddlePhi θ : ℂ) * I))) *
        (((2 * Real.cos φ + r : ℝ) : ℂ) * rayDir₂) =
        -4 * ((2 * Real.cos φ + r : ℝ) : ℂ) * (I * rayDir₂ ^ 4) *
          exp (((3 : ℕ) : ℂ) * ((φ : ℂ) * I)) := by
      simp only [φ]; ring
    rw [hmul, mul_rayDir₂_pow_four]
    have harg : ((3 : ℕ) : ℂ) * ((φ : ℂ) * I) = ((3 * φ : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg]
    push_cast
    ring
  have ht3 : 3 * I * saddleW2 θ ^ 4 = ((-3 : ℝ) : ℂ) * exp (((4 * φ : ℝ) : ℂ) * I) := by
    rw [hw2_eq, mul_pow, ← exp_natCast_mul]
    have hmul : 3 * I * (rayDir₂ ^ 4 * exp (((4 : ℕ) : ℂ) * ((saddlePhi θ : ℂ) * I))) =
        3 * (I * rayDir₂ ^ 4) * exp (((4 : ℕ) : ℂ) * ((φ : ℂ) * I)) := by
      simp only [φ]; ring
    rw [hmul, mul_rayDir₂_pow_four]
    have harg : ((4 : ℕ) : ℂ) * ((φ : ℂ) * I) = ((4 * φ : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg]
    push_cast
    ring
  have hre_calc : (I * w ^ 4 - 4 * I * saddleW2 θ ^ 3 * w + 3 * I * saddleW2 θ ^ 4).re =
      -(2 * Real.cos φ + r) ^ 4 + 4 * (2 * Real.cos φ + r) * Real.cos (3 * φ) -
        3 * Real.cos (4 * φ) := by
    have hrew : I * w ^ 4 - 4 * I * saddleW2 θ ^ 3 * w + 3 * I * saddleW2 θ ^ 4 =
        I * w ^ 4 + (-4 * I * saddleW2 θ ^ 3 * w) + 3 * I * saddleW2 θ ^ 4 := by ring
    rw [hrew, ht1, ht2, ht3]
    simp only [add_re, neg_re, mul_re, ofReal_re, ofReal_im, exp_ofReal_mul_I_re,
      exp_ofReal_mul_I_im]
    ring
  rw [hre_calc]
  set c : ℝ := Real.cos φ
  have hc3 : Real.cos (3 * φ) = 4 * c ^ 3 - 3 * c := Real.cos_three_mul φ
  have hc4 : Real.cos (4 * φ) = 8 * c ^ 4 - 8 * c ^ 2 + 1 := by
    have h1 : Real.cos (4 * φ) = Real.cos (2 * (2 * φ)) := by ring_nf
    rw [h1, Real.cos_two_mul, Real.cos_two_mul]
    ring
  rw [hc3, hc4]
  have hφ_lo : -(Real.pi / 2) ≤ φ := by
    simp only [φ, saddlePhi, saddleAlpha]
    linarith [hθ.1, Real.pi_pos]
  have hφ_hi : φ ≤ Real.pi / 2 := by
    simp only [φ, saddlePhi, saddleAlpha]
    linarith [hθ.2, Real.pi_pos]
  have hc_nonneg : 0 ≤ c := Real.cos_nonneg_of_mem_Icc ⟨hφ_lo, hφ_hi⟩
  have hpoly : -(2 * c + r) ^ 4 + 4 * (2 * c + r) * (4 * c ^ 3 - 3 * c) -
      3 * (8 * c ^ 4 - 8 * c ^ 2 + 1) =
      -r ^ 4 - 8 * c * r ^ 3 - 24 * c ^ 2 * r ^ 2 - (12 * c + 16 * c ^ 3) * r - 3 - 8 * c ^ 4 := by
    ring
  rw [hpoly]
  have h1 : 0 ≤ c * r ^ 3 := by positivity
  have h2 : 0 ≤ c ^ 2 * r ^ 2 := by positivity
  have h3 : 0 ≤ (12 * c + 16 * c ^ 3) * r := by positivity
  have h4 : 0 ≤ c ^ 4 := by positivity
  linarith

private lemma sin_pi_div_24_le : Real.sin (Real.pi / 24) ≤ 2 / 15 := by
  have hcos6 : (866 / 1000 : ℝ) < Real.cos (Real.pi / 6) := by
    rw [Real.cos_pi_div_six]
    have hsq : (866 / 1000 : ℝ) ^ 2 < (Real.sqrt 3 / 2) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hsin12_sq : Real.sin (Real.pi / 12) ^ 2 < 67 / 1000 := by
    have h1 : Real.cos (Real.pi / 6) = 1 - 2 * Real.sin (Real.pi / 12) ^ 2 := by
      rw [show Real.pi / 6 = 2 * (Real.pi / 12) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi / 12)]
    linarith
  have hcos12_nn : 0 ≤ Real.cos (Real.pi / 12) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos12 : (965 / 1000 : ℝ) < Real.cos (Real.pi / 12) := by
    have hsq : (965 / 1000 : ℝ) ^ 2 < Real.cos (Real.pi / 12) ^ 2 := by
      have := Real.sin_sq_add_cos_sq (Real.pi / 12)
      nlinarith
    nlinarith
  have hsin24_sq : Real.sin (Real.pi / 24) ^ 2 < (2 / 15 : ℝ) ^ 2 := by
    have h1 : Real.cos (Real.pi / 12) = 1 - 2 * Real.sin (Real.pi / 24) ^ 2 := by
      rw [show Real.pi / 12 = 2 * (Real.pi / 24) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi / 24)]
    linarith
  have hsin24_nn : 0 ≤ Real.sin (Real.pi / 24) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  nlinarith

private lemma left_ray_re_le {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) Real.pi) {r : ℝ} (hr : 0 ≤ r) :
    let u : ℂ := -saddleD θ + (r : ℂ) * rayDir₁
    (I * (6 * saddleW2 θ ^ 2 * u ^ 2 + 4 * saddleW2 θ * u ^ 3 + u ^ 4)).re ≤ -(1 + r ^ 4) / 4 := by
  intro u
  set φ : ℝ := saddlePhi θ
  obtain ⟨_, _, _, _, _, hsub, hw2_eq, hcross⟩ := saddle_geom θ
  set w : ℂ := saddleW2 θ + u
  have hw_eq : w = ((r - 2 * Real.sin φ : ℝ) : ℂ) * rayDir₁ := by
    simp only [w, u, φ]
    calc
      saddleW2 θ + (-saddleD θ + (r : ℂ) * rayDir₁) =
          (saddleW2 θ - saddleD θ) + (r : ℂ) * rayDir₁ := by ring
      _ = ((-(2 * Real.sin (saddlePhi θ)) : ℝ) : ℂ) * rayDir₁ + (r : ℂ) * rayDir₁ := by rw [hsub]
      _ = ((r - 2 * Real.sin (saddlePhi θ) : ℝ) : ℂ) * rayDir₁ := by push_cast; ring
  have hpoly_eq : I * (6 * saddleW2 θ ^ 2 * u ^ 2 + 4 * saddleW2 θ * u ^ 3 + u ^ 4) =
      I * w ^ 4 - 4 * I * saddleW2 θ ^ 3 * w + 3 * I * saddleW2 θ ^ 4 := by
    simp only [w]
    ring
  rw [hpoly_eq]
  have ht1 : I * w ^ 4 = -(((r - 2 * Real.sin φ) ^ 4 : ℝ) : ℂ) := by
    rw [hw_eq, mul_pow]
    calc
      I * (((r - 2 * Real.sin φ : ℝ) : ℂ) ^ 4 * rayDir₁ ^ 4) =
          ((r - 2 * Real.sin φ : ℝ) : ℂ) ^ 4 * (I * rayDir₁ ^ 4) := by ring
      _ = ((r - 2 * Real.sin φ : ℝ) : ℂ) ^ 4 * (-1) := by rw [mul_rayDir₁_pow_four]
      _ = -(((r - 2 * Real.sin φ) ^ 4 : ℝ) : ℂ) := by push_cast; ring
  have ht2 : -4 * I * saddleW2 θ ^ 3 * w =
      ((-(4 * (r - 2 * Real.sin φ)) : ℝ) : ℂ) * (I * exp (((3 * φ : ℝ) : ℂ) * I)) := by
    rw [hw2_eq, hw_eq, mul_pow, ← exp_natCast_mul]
    have hmul : -4 * I * (rayDir₂ ^ 3 * exp (((3 : ℕ) : ℂ) * ((saddlePhi θ : ℂ) * I))) *
        (((r - 2 * Real.sin φ : ℝ) : ℂ) * rayDir₁) =
        -4 * ((r - 2 * Real.sin φ : ℝ) : ℂ) * ((I * rayDir₂ ^ 3 * rayDir₁) *
          exp (((3 : ℕ) : ℂ) * ((φ : ℂ) * I))) := by
      simp only [φ]; ring
    rw [hmul, hcross]
    have harg : ((3 : ℕ) : ℂ) * ((φ : ℂ) * I) = ((3 * φ : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg]
    push_cast
    ring
  have ht3 : 3 * I * saddleW2 θ ^ 4 = ((-3 : ℝ) : ℂ) * exp (((4 * φ : ℝ) : ℂ) * I) := by
    rw [hw2_eq, mul_pow, ← exp_natCast_mul]
    have hmul : 3 * I * (rayDir₂ ^ 4 * exp (((4 : ℕ) : ℂ) * ((saddlePhi θ : ℂ) * I))) =
        3 * (I * rayDir₂ ^ 4) * exp (((4 : ℕ) : ℂ) * ((φ : ℂ) * I)) := by
      simp only [φ]; ring
    rw [hmul, mul_rayDir₂_pow_four]
    have harg : ((4 : ℕ) : ℂ) * ((φ : ℂ) * I) = ((4 * φ : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg]
    push_cast
    ring
  have hre_calc : (I * w ^ 4 - 4 * I * saddleW2 θ ^ 3 * w + 3 * I * saddleW2 θ ^ 4).re =
      -(r - 2 * Real.sin φ) ^ 4 + 4 * (r - 2 * Real.sin φ) * Real.sin (3 * φ) -
        3 * Real.cos (4 * φ) := by
    have hrew : I * w ^ 4 - 4 * I * saddleW2 θ ^ 3 * w + 3 * I * saddleW2 θ ^ 4 =
        I * w ^ 4 + (-4 * I * saddleW2 θ ^ 3 * w) + 3 * I * saddleW2 θ ^ 4 := by ring
    rw [hrew, ht1, ht2, ht3]
    simp only [add_re, neg_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    ring
  rw [hre_calc]
  set v : ℝ := Real.sin φ
  have hs3 : Real.sin (3 * φ) = 3 * v - 4 * v ^ 3 := Real.sin_three_mul φ
  have hc4 : Real.cos (4 * φ) = 1 - 8 * v ^ 2 + 8 * v ^ 4 := by
    have h1 : Real.cos (4 * φ) = 1 - 2 * Real.sin (2 * φ) ^ 2 := by
      rw [show 4 * φ = 2 * (2 * φ) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (2 * φ)]
    have hsin2 : Real.sin (2 * φ) ^ 2 = 4 * v ^ 2 * (1 - v ^ 2) := by
      rw [Real.sin_two_mul]
      have hcs : Real.cos φ ^ 2 = 1 - v ^ 2 := by
        have := Real.sin_sq_add_cos_sq φ
        linarith
      calc
        (2 * v * Real.cos φ) ^ 2 = 4 * v ^ 2 * Real.cos φ ^ 2 := by ring
        _ = 4 * v ^ 2 * (1 - v ^ 2) := by rw [hcs]
    rw [h1, hsin2]
    ring
  rw [hs3, hc4]
  have hpoly : -(r - 2 * v) ^ 4 + 4 * (r - 2 * v) * (3 * v - 4 * v ^ 3) -
      3 * (1 - 8 * v ^ 2 + 8 * v ^ 4) =
      -r ^ 4 + 8 * v * r ^ 3 - 24 * v ^ 2 * r ^ 2 + (12 * v + 16 * v ^ 3) * r - 3 - 8 * v ^ 4 := by
    ring
  rw [hpoly]
  have hφ_lo : -(Real.pi / 2) ≤ φ := by
    simp only [φ, saddlePhi, saddleAlpha]
    linarith [hθ.1, Real.pi_pos]
  have hφ_hi : φ ≤ Real.pi / 24 := by
    simp only [φ, saddlePhi, saddleAlpha]
    linarith [hθ.2]
  rcases le_or_gt v 0 with hv | hv
  · have hr4 : 0 ≤ r ^ 4 := by positivity
    have h1 : v * r ^ 3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hv (pow_nonneg hr 3)
    have h2 : 0 ≤ v ^ 2 * r ^ 2 := by positivity
    have h3 : (12 * v + 16 * v ^ 3) * r ≤ 0 := by
      have : 12 * v + 16 * v ^ 3 ≤ 0 := by nlinarith [sq_nonneg v]
      exact mul_nonpos_of_nonpos_of_nonneg this hr
    have h4 : 0 ≤ v ^ 4 := by positivity
    linarith
  · have hv_le : v ≤ 2 / 15 :=
      le_trans (Real.sin_le_sin_of_le_of_le_pi_div_two hφ_lo (by linarith [Real.pi_pos]) hφ_hi)
        sin_pi_div_24_le
    have h3 : 8 * v * r ^ 3 ≤ (16 / 15) * r ^ 3 := by
      have : 8 * v ≤ 16 / 15 := by linarith
      exact mul_le_mul_of_nonneg_right this (pow_nonneg hr 3)
    have h1 : (12 * v + 16 * v ^ 3) * r ≤ (5 / 3) * r := by
      have : 12 * v + 16 * v ^ 3 ≤ 5 / 3 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hr
    have h2 : 0 ≤ 24 * v ^ 2 * r ^ 2 := by positivity
    have h4 : 0 ≤ 8 * v ^ 4 := by positivity
    have hsos : 0 ≤ (3 / 4 : ℝ) * r ^ 4 - (16 / 15) * r ^ 3 - (5 / 3) * r + 11 / 4 := by
      have hs1 : 0 ≤ (r ^ 2 - (16 / 15 : ℝ) * r) ^ 2 := sq_nonneg _
      have hs2 : 0 ≤ (r ^ 2 - 2) ^ 2 := sq_nonneg _
      have hs3' : 0 ≤ ((97 / 225 : ℝ) * r - 5 / 6) ^ 2 := sq_nonneg _
      nlinarith
    linarith

private lemma pearceyMoment_centered_triangle (m : ℕ) (T : ℝ) {Z : ℂ} (hZ : Z ≠ 0) :
    let s : ℝ := saddleScale Z
    let z₀ : ℂ := (s : ℂ) * saddleW2 (Complex.arg Z)
    let φ₀ : ℂ := pearceyPhase (T : ℂ) Z z₀
    (-(∫ r in Ioi (0 : ℝ), rayDir₁ * ((r : ℂ) * rayDir₁ - z₀) ^ m *
        exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * rayDir₁))) +
     (∫ r in Ioi (0 : ℝ), rayDir₂ * ((r : ℂ) * rayDir₂ - z₀) ^ m *
        exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * rayDir₂)))) =
      (s : ℂ) ^ (m + 1) * exp φ₀ * (triangleMid m T Z + triangleRight m T Z + triangleLeft m T Z) := by
  intro s z₀ φ₀
  set R : ℝ := ‖Z‖
  set θ : ℝ := Complex.arg Z
  set w₂ : ℂ := saddleW2 θ
  set d : ℂ := saddleD θ
  have hRpos : 0 < R := norm_pos_iff.mpr hZ
  have hspos : 0 < s := Real.rpow_pos_of_pos (by positivity) _
  have hs3 : 4 * s ^ 3 = R := by
    have hpow : s ^ 3 = R / 4 := by
      have : s ^ 3 = ((R / 4) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) := by
        simp only [s, saddleScale, R]
        norm_cast
      rw [this, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  obtain ⟨_, _, hw2_cubed, _, hadd, hsub, _, _⟩ := saddle_geom θ
  have hZ_eq : Z = 4 * (s : ℂ) ^ 3 * w₂ ^ 3 := by
    have hpolar : Z = (R : ℂ) * exp ((θ : ℂ) * I) := (Complex.norm_mul_exp_arg_mul_I Z).symm
    rw [hpolar, ← hw2_cubed, ← hs3]
    push_cast
    ring
  have hphase_id : ∀ u : ℂ, pearceyPhase (T : ℂ) Z (z₀ + (s : ℂ) * u) = φ₀ + saddleDeltaPhi T Z u := by
    intro u
    have hZ_sub : ∀ ζ : ℂ, pearceyPhase (T : ℂ) Z ζ =
        I * (ζ ^ 4 - (T : ℂ) * ζ ^ 2 - (4 * (s : ℂ) ^ 3 * w₂ ^ 3) * ζ) := fun ζ => by
      simp only [pearceyPhase]
      rw [← hZ_eq]
    simp only [φ₀, saddleDeltaPhi, z₀]
    rw [hZ_sub, hZ_sub]
    simp only [s, θ, w₂]
    ring
  let F : ℂ → ℂ := fun ζ => (ζ - z₀) ^ m * exp (pearceyPhase (T : ℂ) Z ζ)
  have hF_diff : Differentiable ℂ F := by
    unfold F pearceyPhase
    fun_prop
  obtain ⟨G, hG⟩ := entire_exists_primitive hF_diff
  set φ : ℝ := saddlePhi θ
  set r₁ : ℝ := -(2 * s * Real.sin φ)
  set r₂ : ℝ := 2 * s * Real.cos φ
  have hp1 : (r₁ : ℂ) * rayDir₁ = (s : ℂ) * (w₂ - d) := by
    rw [show w₂ - d = ((-(2 * Real.sin φ) : ℝ) : ℂ) * rayDir₁ from hsub]
    simp only [r₁]
    push_cast
    ring
  have hp2 : (r₂ : ℂ) * rayDir₂ = (s : ℂ) * (w₂ + d) := by
    rw [show w₂ + d = ((2 * Real.cos φ : ℝ) : ℂ) * rayDir₂ from hadd]
    simp only [r₂]
    push_cast
    ring
  have hint_F_ray : ∀ {e : ℂ}, I * e ^ 4 = -1 → ‖e‖ = 1 → ∀ c : ℝ,
      IntegrableOn (fun r : ℝ => e * F ((r : ℂ) * e)) (Ioi c) := by
    intro e he4 hen c
    have hshift_int : IntegrableOn (fun r : ℝ => e * F (((c + r : ℝ) : ℂ) * e)) (Ioi (0 : ℝ)) := by
      set a : ℂ := (c : ℂ) * e
      set M : ℝ := max (max (max ‖a‖ ‖(T : ℂ)‖) ‖Z‖) ‖z₀‖
      have hM : 0 ≤ M := le_trans (norm_nonneg z₀) (le_max_right _ _)
      obtain ⟨C0, _, hre⟩ := re_pearceyPhase_ray_bound he4 hen hM
      obtain ⟨K, _, hpow⟩ := pow_add_mul_exp_neg_quartic_le m (show 0 ≤ 2 * M by linarith)
      have hint_exp : IntegrableOn (fun r : ℝ => K * Real.exp C0 * Real.exp (-r)) (Ioi (0 : ℝ)) := by
        have h1 : IntegrableOn (fun r : ℝ => Real.exp ((-1 : ℝ) * r)) (Ioi (0 : ℝ)) :=
          integrableOn_exp_mul_Ioi (by norm_num) 0
        have h2 : IntegrableOn (fun r : ℝ => K * Real.exp C0 * Real.exp ((-1 : ℝ) * r)) (Ioi (0 : ℝ)) :=
          h1.const_mul (K * Real.exp C0)
        exact h2.congr_fun (fun r _ => by simp) measurableSet_Ioi
      have hmeas : AEStronglyMeasurable (fun r : ℝ => e * F (((c + r : ℝ) : ℂ) * e))
          (volume.restrict (Ioi (0 : ℝ))) :=
        (continuous_const.mul (hF_diff.continuous.comp (by fun_prop))).aestronglyMeasurable
      refine hint_exp.mono' hmeas ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
      have hrew : ((c + r : ℝ) : ℂ) * e = a + (r : ℂ) * e := by
        simp only [a]; push_cast; ring
      rw [hrew]
      simp only [F, norm_mul, hen, one_mul, norm_pow, Complex.norm_exp]
      have hzeta : ‖a + (r : ℂ) * e - z₀‖ ≤ 2 * M + r := by
        calc
          ‖a + (r : ℂ) * e - z₀‖ ≤ ‖a + (r : ℂ) * e‖ + ‖z₀‖ := norm_sub_le _ _
          _ ≤ ‖a‖ + ‖(r : ℂ) * e‖ + ‖z₀‖ := by linarith [norm_add_le a ((r : ℂ) * e)]
          _ = ‖a‖ + r + ‖z₀‖ := by
            simp [hen, Real.norm_of_nonneg hr.le]
          _ ≤ M + r + M := by
            have haM : ‖a‖ ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
            have hzM : ‖z₀‖ ≤ M := le_max_right _ _
            linarith
          _ = 2 * M + r := by ring
      have h1 : ‖a + (r : ℂ) * e - z₀‖ ^ m ≤ (2 * M + r) ^ m :=
        pow_le_pow_left₀ (norm_nonneg _) hzeta m
      have h2 : Real.exp (pearceyPhase (T : ℂ) Z (a + (r : ℂ) * e)).re ≤
          Real.exp (-(r ^ 4 / 2)) * Real.exp C0 := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (hre a (T : ℂ) Z
          (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
          (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
          (le_trans (le_max_right _ _) (le_max_left _ _)) r hr.le)
      calc
        ‖a + (r : ℂ) * e - z₀‖ ^ m * Real.exp (pearceyPhase (T : ℂ) Z (a + (r : ℂ) * e)).re
          ≤ (2 * M + r) ^ m * (Real.exp (-(r ^ 4 / 2)) * Real.exp C0) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (pow_nonneg (by linarith [hr.le]) m)
        _ = ((2 * M + r) ^ m * Real.exp (-(r ^ 4 / 2))) * Real.exp C0 := by ring
        _ ≤ (K * Real.exp (-r)) * Real.exp C0 :=
            mul_le_mul_of_nonneg_right (hpow r hr.le) (Real.exp_pos _).le
        _ = K * Real.exp C0 * Real.exp (-r) := by ring
    have hm : MeasurableEmbedding (fun r : ℝ => c + r) :=
      (Homeomorph.addLeft c).measurableEmbedding
    have hpre : (fun r : ℝ => c + r) ⁻¹' Ioi c = Ioi (0 : ℝ) := by
      ext r
      simp only [mem_preimage, mem_Ioi]
      constructor <;> intro h <;> linarith
    have h1 := (hm.integrableOn_map_iff (f := fun r : ℝ => e * F ((r : ℂ) * e))
      (μ := volume) (s := Ioi c)).mpr (by rw [hpre]; exact hshift_int)
    rw [(measurePreserving_add_left (volume : Measure ℝ) c).map_eq] at h1
    exact h1
  have hsplit1 := ray_split_at (f := fun r : ℝ => rayDir₁ * F ((r : ℂ) * rayDir₁))
    r₁ (hint_F_ray mul_rayDir₁_pow_four norm_rayDir₁ (min 0 r₁))
  have hsplit2 := ray_split_at (f := fun r : ℝ => rayDir₂ * F ((r : ℂ) * rayDir₂))
    r₂ (hint_F_ray mul_rayDir₂_pow_four norm_rayDir₂ (min 0 r₂))
  have hseg1 : (∫ r : ℝ in (0 : ℝ)..r₁, rayDir₁ * F ((r : ℂ) * rayDir₁)) =
      G ((s : ℂ) * (w₂ - d)) - G 0 := by
    have h := integral_segment_eq_sub_primitive hG hF_diff.continuous 0 rayDir₁ 0 r₁
    simpa [hp1] using h
  have hseg2 : (∫ r : ℝ in (0 : ℝ)..r₂, rayDir₂ * F ((r : ℂ) * rayDir₂)) =
      G ((s : ℂ) * (w₂ + d)) - G 0 := by
    have h := integral_segment_eq_sub_primitive hG hF_diff.continuous 0 rayDir₂ 0 r₂
    simpa [hp2] using h
  have hmid_seg : (∫ t : ℝ in (-1 : ℝ)..1, ((s : ℂ) * d) * F (z₀ + (t : ℂ) * ((s : ℂ) * d))) =
      G ((s : ℂ) * (w₂ + d)) - G ((s : ℂ) * (w₂ - d)) := by
    have h := integral_segment_eq_sub_primitive hG hF_diff.continuous z₀ ((s : ℂ) * d) (-1) 1
    have hhi : z₀ + ((1 : ℝ) : ℂ) * ((s : ℂ) * d) = (s : ℂ) * (w₂ + d) := by
      simp only [z₀, w₂, θ]; push_cast; ring
    have hlo : z₀ + ((-1 : ℝ) : ℂ) * ((s : ℂ) * d) = (s : ℂ) * (w₂ - d) := by
      simp only [z₀, w₂, θ]; push_cast; ring
    rw [hhi, hlo] at h
    exact h
  have hmid_scale : (∫ t : ℝ in (-1 : ℝ)..1, ((s : ℂ) * d) * F (z₀ + (t : ℂ) * ((s : ℂ) * d))) =
      (s : ℂ) ^ (m + 1) * exp φ₀ * triangleMid m T Z := by
    unfold triangleMid
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hz_eq : z₀ + (t : ℂ) * ((s : ℂ) * d) = z₀ + (s : ℂ) * ((t : ℂ) * d) := by ring
    rw [hz_eq]
    simp only [F]
    rw [add_sub_cancel_left, hphase_id, exp_add, mul_pow, pow_succ]
    simp only [d, θ]
    ring
  have hright_scale : (∫ r in Ioi (0 : ℝ), rayDir₂ * F (((r₂ + r : ℝ) : ℂ) * rayDir₂)) =
      (s : ℂ) ^ (m + 1) * exp φ₀ * triangleRight m T Z := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun r : ℝ => rayDir₂ * F (((r₂ + r : ℝ) : ℂ) * rayDir₂)) (0 : ℝ) hspos
    simp only [mul_zero] at hcomp
    have hrew : (∫ r in Ioi (0 : ℝ), rayDir₂ * F (((r₂ + r : ℝ) : ℂ) * rayDir₂)) =
        (s : ℂ) * ∫ r in Ioi (0 : ℝ), rayDir₂ * F (((r₂ + s * r : ℝ) : ℂ) * rayDir₂) := by
      have h1 : (s : ℂ)⁻¹ * (∫ r in Ioi (0 : ℝ), rayDir₂ * F (((r₂ + r : ℝ) : ℂ) * rayDir₂)) =
          ∫ r in Ioi (0 : ℝ), rayDir₂ * F (((r₂ + s * r : ℝ) : ℂ) * rayDir₂) := by
        simpa [Complex.real_smul, Complex.ofReal_inv] using hcomp.symm
      have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hspos.ne'
      rw [← h1, ← mul_assoc, mul_inv_cancel₀ hsne, one_mul]
    unfold triangleRight
    rw [hrew, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    have hz_eq : ((r₂ + s * r : ℝ) : ℂ) * rayDir₂ = z₀ + (s : ℂ) * (d + (r : ℂ) * rayDir₂) := by
      calc
        ((r₂ + s * r : ℝ) : ℂ) * rayDir₂ = (r₂ : ℂ) * rayDir₂ + (s : ℂ) * ((r : ℂ) * rayDir₂) := by
          push_cast; ring
        _ = (s : ℂ) * (w₂ + d) + (s : ℂ) * ((r : ℂ) * rayDir₂) := by rw [hp2]
        _ = z₀ + (s : ℂ) * (d + (r : ℂ) * rayDir₂) := by simp only [z₀, w₂, θ]; ring
    rw [hz_eq]
    simp only [F]
    rw [add_sub_cancel_left, hphase_id, exp_add, mul_pow, pow_succ]
    simp only [d, θ]
    ring
  have hleft_scale : -(∫ r in Ioi (0 : ℝ), rayDir₁ * F (((r₁ + r : ℝ) : ℂ) * rayDir₁)) =
      (s : ℂ) ^ (m + 1) * exp φ₀ * triangleLeft m T Z := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun r : ℝ => rayDir₁ * F (((r₁ + r : ℝ) : ℂ) * rayDir₁)) (0 : ℝ) hspos
    simp only [mul_zero] at hcomp
    have hrew : (∫ r in Ioi (0 : ℝ), rayDir₁ * F (((r₁ + r : ℝ) : ℂ) * rayDir₁)) =
        (s : ℂ) * ∫ r in Ioi (0 : ℝ), rayDir₁ * F (((r₁ + s * r : ℝ) : ℂ) * rayDir₁) := by
      have h1 : (s : ℂ)⁻¹ * (∫ r in Ioi (0 : ℝ), rayDir₁ * F (((r₁ + r : ℝ) : ℂ) * rayDir₁)) =
          ∫ r in Ioi (0 : ℝ), rayDir₁ * F (((r₁ + s * r : ℝ) : ℂ) * rayDir₁) := by
        simpa [Complex.real_smul, Complex.ofReal_inv] using hcomp.symm
      have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hspos.ne'
      rw [← h1, ← mul_assoc, mul_inv_cancel₀ hsne, one_mul]
    unfold triangleLeft
    rw [hrew, mul_neg, neg_inj, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    have hz_eq : ((r₁ + s * r : ℝ) : ℂ) * rayDir₁ = z₀ + (s : ℂ) * (-d + (r : ℂ) * rayDir₁) := by
      calc
        ((r₁ + s * r : ℝ) : ℂ) * rayDir₁ = (r₁ : ℂ) * rayDir₁ + (s : ℂ) * ((r : ℂ) * rayDir₁) := by
          push_cast; ring
        _ = (s : ℂ) * (w₂ - d) + (s : ℂ) * ((r : ℂ) * rayDir₁) := by rw [hp1]
        _ = z₀ + (s : ℂ) * (-d + (r : ℂ) * rayDir₁) := by simp only [z₀, w₂, θ]; ring
    rw [hz_eq]
    simp only [F]
    rw [add_sub_cancel_left, hphase_id, exp_add, mul_pow, pow_succ]
    simp only [d, θ]
    ring
  have hlhs : -(∫ r in Ioi (0 : ℝ), rayDir₁ * F ((r : ℂ) * rayDir₁)) +
      (∫ r in Ioi (0 : ℝ), rayDir₂ * F ((r : ℂ) * rayDir₂)) =
      (s : ℂ) ^ (m + 1) * exp φ₀ * (triangleMid m T Z + triangleRight m T Z + triangleLeft m T Z) := by
    rw [hsplit1, hsplit2, hseg1, hseg2]
    have hfin : -(G ((s : ℂ) * (w₂ - d)) - G 0) + (G ((s : ℂ) * (w₂ + d)) - G 0) =
        (s : ℂ) ^ (m + 1) * exp φ₀ * triangleMid m T Z := by
      rw [← hmid_scale, hmid_seg]
      ring
    linear_combination hfin + hright_scale + hleft_scale
  simpa only [F, mul_assoc] using hlhs

private lemma exp_neg_le_inv_pow (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ (k.factorial : ℝ) / x ^ k := by
  have h1 : x ^ k / (k.factorial : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx.le k
  have h2 : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  rw [h2, div_eq_mul_inv]
  have hpos1 : 0 < x ^ k / (k.factorial : ℝ) := by positivity
  have hinv := inv_anti₀ hpos1 h1
  simpa [inv_div, div_eq_mul_inv] using hinv

private lemma integrable_pow_mul_exp_neg_half_sq (m : ℕ) :
    Integrable (fun x : ℝ => |x| ^ m * Real.exp (-(x ^ 2 / 2))) := by
  have hdom : Integrable (fun x : ℝ => ((m.factorial : ℝ) * Real.exp 2) * Real.exp (-|x|)) := by
    have h1 : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
      have hp : IntegrableOn (fun x : ℝ => Real.exp ((-1 : ℝ) * x)) (Ioi (0 : ℝ)) :=
        integrableOn_exp_mul_Ioi (by norm_num) 0
      have hm : IntegrableOn (fun x : ℝ => Real.exp ((1 : ℝ) * x)) (Iic (0 : ℝ)) :=
        integrableOn_exp_mul_Iic (by norm_num) 0
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
      constructor
      · refine hm.congr_fun (fun x hx => ?_) measurableSet_Iic
        rw [abs_of_nonpos hx]; ring_nf
      · refine hp.congr_fun (fun x hx => ?_) measurableSet_Ioi
        rw [abs_of_pos hx]; ring_nf
    exact h1.const_mul _
  refine hdom.mono' (by fun_prop : Continuous (fun x : ℝ => |x| ^ m * Real.exp (-(x ^ 2 / 2)))).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity)]
  have hfac : |x| ^ m ≤ (m.factorial : ℝ) * Real.exp |x| := by
    have h := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) m
    have hf : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    exact (div_le_iff₀ hf).mp h |>.trans (by rw [mul_comm])
  have hsq : 2 * |x| - 2 ≤ x ^ 2 / 2 := by
    have h1 : 0 ≤ (|x| - 2) ^ 2 / 2 := by positivity
    have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith
  have hexp : Real.exp |x| * Real.exp (-(x ^ 2 / 2)) ≤ Real.exp 2 * Real.exp (-|x|) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    |x| ^ m * Real.exp (-(x ^ 2 / 2))
      ≤ ((m.factorial : ℝ) * Real.exp |x|) * Real.exp (-(x ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le
    _ = (m.factorial : ℝ) * (Real.exp |x| * Real.exp (-(x ^ 2 / 2))) := by ring
    _ ≤ (m.factorial : ℝ) * (Real.exp 2 * Real.exp (-|x|)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (m.factorial : ℝ) * Real.exp 2 * Real.exp (-|x|) := by ring

private lemma integrableOn_pow_mul_exp_neg_eighth_quartic (m : ℕ) :
    IntegrableOn (fun r : ℝ => (1 + r) ^ m * Real.exp (-(r ^ 4 / 8))) (Ioi (0 : ℝ)) := by
  have hdom : IntegrableOn (fun r : ℝ => ((m.factorial : ℝ) * Real.exp 9) * Real.exp (-r)) (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun r : ℝ => Real.exp ((-1 : ℝ) * r)) (Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_Ioi (by norm_num) 0
    have h2 : IntegrableOn (fun r : ℝ => ((m.factorial : ℝ) * Real.exp 9) * Real.exp ((-1 : ℝ) * r)) (Ioi (0 : ℝ)) :=
      h1.const_mul ((m.factorial : ℝ) * Real.exp 9)
    exact h2.congr_fun (fun r _ => by simp) measurableSet_Ioi
  refine hdom.mono'
    (by fun_prop : Continuous (fun r : ℝ => (1 + r) ^ m * Real.exp (-(r ^ 4 / 8)))).aestronglyMeasurable ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
  have hr0 : 0 < r := hr
  rw [Real.norm_of_nonneg (by positivity)]
  have hfac : (1 + r) ^ m ≤ (m.factorial : ℝ) * Real.exp (1 + r) := by
    have h := Real.pow_div_factorial_le_exp (1 + r) (by linarith) m
    have hf : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    exact (div_le_iff₀ hf).mp h |>.trans (by rw [mul_comm])
  have hq : 2 * r - 8 ≤ r ^ 4 / 8 := by
    rcases le_or_gt r 4 with h | h
    · have : 0 ≤ r ^ 4 / 8 := by positivity
      linarith
    · have hr2 : 16 < r ^ 2 := by nlinarith
      have hr3 : 64 < r ^ 3 := by nlinarith
      nlinarith
  have hexp : Real.exp (1 + r) * Real.exp (-(r ^ 4 / 8)) ≤ Real.exp 9 * Real.exp (-r) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    (1 + r) ^ m * Real.exp (-(r ^ 4 / 8))
      ≤ ((m.factorial : ℝ) * Real.exp (1 + r)) * Real.exp (-(r ^ 4 / 8)) :=
        mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le
    _ = (m.factorial : ℝ) * (Real.exp (1 + r) * Real.exp (-(r ^ 4 / 8))) := by ring
    _ ≤ (m.factorial : ℝ) * (Real.exp 9 * Real.exp (-r)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (m.factorial : ℝ) * Real.exp 9 * Real.exp (-r) := by ring

private lemma triangle_pieces_upper_bounds (m : ℕ) (T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Z : ℂ}, 0 ≤ Z.im →
      64 * (|T| + 1) ≤ saddleScale Z ^ 2 →
      ‖triangleMid m T Z‖ ≤ K * saddleScale Z ^ (-2 * (m : ℤ) - 2) ∧
      ‖triangleRight m T Z‖ ≤ K * Real.exp (-(saddleScale Z ^ 4 / 8)) ∧
      ‖triangleLeft m T Z‖ ≤ K * Real.exp (-(saddleScale Z ^ 4 / 8)) := by
  set I_mid : ℝ := ∫ x : ℝ, |x| ^ m * Real.exp (-(x ^ 2 / 2))
  set I_ray : ℝ := ∫ r in Ioi (0 : ℝ), (1 + r) ^ m * Real.exp (-(r ^ 4 / 8))
  have hImid_nn : 0 ≤ I_mid := integral_nonneg fun x => by positivity
  have hIray_nn : 0 ≤ I_ray := setIntegral_nonneg measurableSet_Ioi fun r hr => by
    have hr0 : 0 < r := hr
    positivity
  set K : ℝ := max (Real.exp (4 * T ^ 2) * I_mid) I_ray
  refine ⟨K, le_trans hIray_nn (le_max_right _ _), fun {Z} hZim hs2 => ?_⟩
  set s : ℝ := saddleScale Z
  set θ : ℝ := Complex.arg Z
  set w₂ : ℂ := saddleW2 θ
  set d : ℂ := saddleD θ
  have hs_pos : 0 < s := by
    have h1 : (0 : ℝ) < 64 * (|T| + 1) := by positivity
    have h2 : 0 < s ^ 2 := lt_of_lt_of_le h1 hs2
    have hRnn : 0 ≤ ‖Z‖ / 4 := by positivity
    have hsnn : 0 ≤ s := Real.rpow_nonneg hRnn _
    exact lt_of_le_of_ne hsnn (fun h => by rw [← h] at h2; norm_num at h2)
  have hs1 : 1 ≤ s := by
    have h1 : 1 ≤ s ^ 2 := by linarith [abs_nonneg T]
    nlinarith
  have hθ : θ ∈ Icc (0 : ℝ) Real.pi := ⟨Complex.arg_nonneg_iff.mpr hZim, Complex.arg_le_pi Z⟩
  obtain ⟨hw2, hd, _, _, _, _, _, _⟩ := saddle_geom θ
  refine ⟨?_, ?_, ?_⟩
  · have hnorm_le : ‖triangleMid m T Z‖ ≤ ∫ t : ℝ in (-1 : ℝ)..1,
        |t| ^ m * Real.exp (-(s ^ 4 * t ^ 2 / 2) + 4 * T ^ 2) := by
      unfold triangleMid
      refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_ ?_
      · filter_upwards with t ht
        have habs : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2⟩
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
        rw [show ‖saddleD (Complex.arg Z)‖ = 1 from hd, one_mul, mul_one]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (abs_nonneg t) m)
        have hre1 : (saddleDeltaPhi T Z ((t : ℂ) * d)).re =
            s ^ 4 * (I * (6 * w₂ ^ 2 * ((t : ℂ) * d) ^ 2 +
              4 * w₂ * ((t : ℂ) * d) ^ 3 + ((t : ℂ) * d) ^ 4)).re -
            (I * (T : ℂ) * (s : ℂ) ^ 2 * (2 * w₂ * ((t : ℂ) * d) + ((t : ℂ) * d) ^ 2)).re := by
          simp only [saddleDeltaPhi, sub_re, s, θ, w₂]
          congr 1
          have hsc : (saddleScale Z : ℂ) ^ 4 = ((saddleScale Z ^ 4 : ℝ) : ℂ) := by push_cast; rfl
          rw [hsc, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        change (saddleDeltaPhi T Z ((t : ℂ) * d)).re ≤ _
        rw [hre1]
        have hdg : (I * (6 * w₂ ^ 2 * ((t : ℂ) * d) ^ 2 +
            4 * w₂ * ((t : ℂ) * d) ^ 3 + ((t : ℂ) * d) ^ 4)).re ≤ -t ^ 2 :=
          middle_seg_re_le θ t habs
        have hTterm : -(I * (T : ℂ) * (s : ℂ) ^ 2 *
            (2 * w₂ * ((t : ℂ) * d) + ((t : ℂ) * d) ^ 2)).re ≤
            |T| * s ^ 2 * (2 * |t| + t ^ 2) := by
          refine le_trans (neg_le_abs _) (le_trans (Complex.abs_re_le_norm _) ?_)
          rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc
            ‖2 * w₂ * ((t : ℂ) * d) + ((t : ℂ) * d) ^ 2‖
              ≤ ‖2 * w₂ * ((t : ℂ) * d)‖ + ‖((t : ℂ) * d) ^ 2‖ := norm_add_le _ _
            _ = 2 * |t| + t ^ 2 := by
              simp [w₂, d, hw2, hd, sq_abs]
        have hcs : 2 * |T| * s ^ 2 * |t| ≤ s ^ 4 * t ^ 2 / 4 + 4 * T ^ 2 := by
          have hsq : 0 ≤ s ^ 4 * |t| ^ 2 / 4 - 2 * |T| * s ^ 2 * |t| + 4 * |T| ^ 2 := by
            have := sq_nonneg (s ^ 2 * |t| / 2 - 2 * |T|)
            nlinarith
          rw [sq_abs, sq_abs] at hsq
          linarith
        have hT2 : |T| * s ^ 2 * t ^ 2 ≤ s ^ 4 * t ^ 2 / 4 := by
          have : |T| ≤ s ^ 2 / 4 := by linarith [abs_nonneg T]
          have : 0 ≤ s ^ 2 * t ^ 2 := by positivity
          nlinarith
        have hs4nn : 0 ≤ s ^ 4 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hdg hs4nn]
      · exact (by fun_prop : Continuous (fun t : ℝ =>
          |t| ^ m * Real.exp (-(s ^ 4 * t ^ 2 / 2) + 4 * T ^ 2))).intervalIntegrable (-1) 1
    have hcomp : (∫ t : ℝ in (-1 : ℝ)..1, |t| ^ m * Real.exp (-(s ^ 4 * t ^ 2 / 2) + 4 * T ^ 2)) ≤
        Real.exp (4 * T ^ 2) * I_mid * s ^ (-2 * (m : ℤ) - 2) := by
      have hpull : (∫ t : ℝ in (-1 : ℝ)..1, |t| ^ m * Real.exp (-(s ^ 4 * t ^ 2 / 2) + 4 * T ^ 2)) =
          Real.exp (4 * T ^ 2) * ∫ t : ℝ in (-1 : ℝ)..1, |t| ^ m * Real.exp (-((s ^ 2 * t) ^ 2 / 2)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [Real.exp_add]
        have : s ^ 4 * t ^ 2 / 2 = (s ^ 2 * t) ^ 2 / 2 := by ring
        rw [this]
        ring
      rw [hpull]
      have hsub := intervalIntegral.integral_comp_mul_left
        (fun x : ℝ => |x| ^ m * Real.exp (-(x ^ 2 / 2))) (a := (-1 : ℝ)) (b := 1)
        (sq_pos_of_pos hs_pos).ne'
      have hrew_sub : (∫ t : ℝ in (-1 : ℝ)..1, |t| ^ m * Real.exp (-((s ^ 2 * t) ^ 2 / 2))) =
          (s ^ 2) ^ (-(m : ℤ) - 1) * ∫ x : ℝ in (-(s ^ 2))..(s ^ 2), |x| ^ m * Real.exp (-(x ^ 2 / 2)) := by
        have h1 : (∫ t : ℝ in (-1 : ℝ)..1, |s ^ 2 * t| ^ m * Real.exp (-((s ^ 2 * t) ^ 2 / 2))) =
            (s ^ 2)⁻¹ * ∫ x : ℝ in (-(s ^ 2))..(s ^ 2), |x| ^ m * Real.exp (-(x ^ 2 / 2)) := by
          simpa [smul_eq_mul] using hsub
        have h2 : (∫ t : ℝ in (-1 : ℝ)..1, |s ^ 2 * t| ^ m * Real.exp (-((s ^ 2 * t) ^ 2 / 2))) =
            (s ^ 2) ^ m * ∫ t : ℝ in (-1 : ℝ)..1, |t| ^ m * Real.exp (-((s ^ 2 * t) ^ 2 / 2)) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [abs_mul, abs_of_pos (sq_pos_of_pos hs_pos), mul_pow]
          ring
        rw [h2] at h1
        have hs2ne : (s ^ 2 : ℝ) ≠ 0 := (sq_pos_of_pos hs_pos).ne'
        have hpow_ne : ((s ^ 2) ^ m : ℝ) ≠ 0 := pow_ne_zero m hs2ne
        have h3 : (∫ t : ℝ in (-1 : ℝ)..1, |t| ^ m * Real.exp (-((s ^ 2 * t) ^ 2 / 2))) =
            ((s ^ 2) ^ m)⁻¹ * ((s ^ 2)⁻¹ * ∫ x : ℝ in (-(s ^ 2))..(s ^ 2),
              |x| ^ m * Real.exp (-(x ^ 2 / 2))) := by
          rw [← h1, ← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul]
        rw [h3, ← mul_assoc]
        congr 1
        rw [sub_eq_add_neg, zpow_add₀ hs2ne, zpow_neg, zpow_natCast, zpow_neg_one]
      rw [hrew_sub]
      have hfull : (∫ x : ℝ in (-(s ^ 2))..(s ^ 2), |x| ^ m * Real.exp (-(x ^ 2 / 2))) ≤ I_mid := by
        rw [intervalIntegral.integral_of_le (by nlinarith : -(s ^ 2) ≤ s ^ 2)]
        exact setIntegral_le_integral (integrable_pow_mul_exp_neg_half_sq m)
          (Eventually.of_forall fun x => by positivity)
      have hzpow : (s ^ 2) ^ (-(m : ℤ) - 1) = s ^ (-2 * (m : ℤ) - 2) := by
        rw [← zpow_natCast s 2, ← zpow_mul]
        congr 1
        omega
      rw [hzpow]
      have hmul := mul_le_mul_of_nonneg_left hfull (show 0 ≤ Real.exp (4 * T ^ 2) * s ^ (-2 * (m : ℤ) - 2) by positivity)
      linarith [show Real.exp (4 * T ^ 2) * (s ^ (-2 * (m : ℤ) - 2) *
          ∫ x : ℝ in (-(s ^ 2))..(s ^ 2), |x| ^ m * Real.exp (-(x ^ 2 / 2))) =
          Real.exp (4 * T ^ 2) * s ^ (-2 * (m : ℤ) - 2) *
          ∫ x : ℝ in (-(s ^ 2))..(s ^ 2), |x| ^ m * Real.exp (-(x ^ 2 / 2)) by ring,
        show Real.exp (4 * T ^ 2) * s ^ (-2 * (m : ℤ) - 2) * I_mid =
          Real.exp (4 * T ^ 2) * I_mid * s ^ (-2 * (m : ℤ) - 2) by ring]
    calc
      ‖triangleMid m T Z‖ ≤ Real.exp (4 * T ^ 2) * I_mid * s ^ (-2 * (m : ℤ) - 2) := le_trans hnorm_le hcomp
      _ ≤ K * s ^ (-2 * (m : ℤ) - 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hpt : ∀ r ∈ Ioi (0 : ℝ),
        ‖rayDir₂ * (d + (r : ℂ) * rayDir₂) ^ m * exp (saddleDeltaPhi T Z (d + (r : ℂ) * rayDir₂))‖ ≤
          Real.exp (-(s ^ 4 / 8)) * ((1 + r) ^ m * Real.exp (-(r ^ 4 / 8))) := by
      intro r hr
      set u : ℂ := d + (r : ℂ) * rayDir₂
      have hu_norm : ‖u‖ ≤ 1 + r := by
        calc
          ‖d + (r : ℂ) * rayDir₂‖ ≤ ‖d‖ + ‖(r : ℂ) * rayDir₂‖ := norm_add_le _ _
          _ = 1 + r := by simp [d, hd, norm_rayDir₂, Real.norm_of_nonneg hr.le]
      rw [norm_mul, norm_mul, norm_rayDir₂, one_mul, norm_pow, Complex.norm_exp]
      have hre : (saddleDeltaPhi T Z u).re ≤ -(s ^ 4 / 8) - r ^ 4 / 8 := by
        have hre1 : (saddleDeltaPhi T Z u).re =
            s ^ 4 * (I * (6 * w₂ ^ 2 * u ^ 2 + 4 * w₂ * u ^ 3 + u ^ 4)).re -
            (I * (T : ℂ) * (s : ℂ) ^ 2 * (2 * w₂ * u + u ^ 2)).re := by
          simp only [saddleDeltaPhi, sub_re, s, θ, w₂]
          congr 1
          have hsc : (saddleScale Z : ℂ) ^ 4 = ((saddleScale Z ^ 4 : ℝ) : ℂ) := by push_cast; rfl
          rw [hsc, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        rw [hre1]
        have hdg := right_ray_re_le hθ hr.le
        dsimp only at hdg
        have hTterm : -(I * (T : ℂ) * (s : ℂ) ^ 2 * (2 * w₂ * u + u ^ 2)).re ≤
            |T| * s ^ 2 * (8 * (1 + r ^ 4)) := by
          refine le_trans (neg_le_abs _) (le_trans (Complex.abs_re_le_norm _) ?_)
          rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : ‖2 * w₂ * u + u ^ 2‖ ≤ 2 * (1 + r) + (1 + r) ^ 2 := by
            calc
              ‖2 * w₂ * u + u ^ 2‖ ≤ ‖2 * w₂ * u‖ + ‖u ^ 2‖ := norm_add_le _ _
              _ = 2 * ‖u‖ + ‖u‖ ^ 2 := by simp [w₂, hw2]
              _ ≤ 2 * (1 + r) + (1 + r) ^ 2 := by nlinarith [norm_nonneg u]
          have h2 : 2 * (1 + r) + (1 + r) ^ 2 ≤ 8 * (1 + r ^ 4) := by
            have : 0 ≤ (r - 1) ^ 2 := sq_nonneg _
            have : 0 ≤ (r ^ 2 - 1) ^ 2 := sq_nonneg _
            nlinarith [hr.le]
          linarith
        have h8 : |T| * s ^ 2 * (8 * (1 + r ^ 4)) ≤ (s ^ 4 / 8) * (1 + r ^ 4) := by
          have : 8 * |T| ≤ s ^ 2 / 8 := by linarith [abs_nonneg T]
          have : 0 ≤ s ^ 2 * (1 + r ^ 4) := by positivity
          nlinarith
        have hs2_ge1 : 1 ≤ s ^ 2 := by nlinarith
        have hs41 : 1 ≤ s ^ 4 := by nlinarith
        have hs4nn : 0 ≤ s ^ 4 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hdg hs4nn, pow_nonneg hr.le 4]
      have hpow : ‖u‖ ^ m ≤ (1 + r) ^ m := pow_le_pow_left₀ (norm_nonneg u) hu_norm m
      have hexp : Real.exp (saddleDeltaPhi T Z u).re ≤ Real.exp (-(s ^ 4 / 8)) * Real.exp (-(r ^ 4 / 8)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      calc
        ‖u‖ ^ m * Real.exp (saddleDeltaPhi T Z u).re
          ≤ (1 + r) ^ m * (Real.exp (-(s ^ 4 / 8)) * Real.exp (-(r ^ 4 / 8))) :=
            mul_le_mul hpow hexp (Real.exp_pos _).le (pow_nonneg (by linarith [hr.le]) m)
        _ = Real.exp (-(s ^ 4 / 8)) * ((1 + r) ^ m * Real.exp (-(r ^ 4 / 8))) := by ring
    have hint_dom := (integrableOn_pow_mul_exp_neg_eighth_quartic m).const_mul (Real.exp (-(s ^ 4 / 8)))
    have hint_R : IntegrableOn (fun r : ℝ =>
        rayDir₂ * (d + (r : ℂ) * rayDir₂) ^ m * exp (saddleDeltaPhi T Z (d + (r : ℂ) * rayDir₂)))
        (Ioi (0 : ℝ)) := by
      have hcont_R : Continuous (fun r : ℝ =>
          rayDir₂ * (d + (r : ℂ) * rayDir₂) ^ m * exp (saddleDeltaPhi T Z (d + (r : ℂ) * rayDir₂))) := by
        unfold saddleDeltaPhi
        fun_prop
      refine hint_dom.mono' hcont_R.aestronglyMeasurable ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
      exact hpt r hr
    unfold triangleRight
    calc
      ‖∫ r in Ioi (0 : ℝ),
          rayDir₂ * (d + (r : ℂ) * rayDir₂) ^ m * exp (saddleDeltaPhi T Z (d + (r : ℂ) * rayDir₂))‖
        ≤ ∫ r in Ioi (0 : ℝ),
          ‖rayDir₂ * (d + (r : ℂ) * rayDir₂) ^ m * exp (saddleDeltaPhi T Z (d + (r : ℂ) * rayDir₂))‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ r in Ioi (0 : ℝ),
          Real.exp (-(s ^ 4 / 8)) * ((1 + r) ^ m * Real.exp (-(r ^ 4 / 8))) :=
        setIntegral_mono_on hint_R.norm hint_dom measurableSet_Ioi hpt
      _ = I_ray * Real.exp (-(s ^ 4 / 8)) := by rw [integral_const_mul, mul_comm]
      _ ≤ K * Real.exp (-(s ^ 4 / 8)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · have hpt : ∀ r ∈ Ioi (0 : ℝ),
        ‖rayDir₁ * (-d + (r : ℂ) * rayDir₁) ^ m * exp (saddleDeltaPhi T Z (-d + (r : ℂ) * rayDir₁))‖ ≤
          Real.exp (-(s ^ 4 / 8)) * ((1 + r) ^ m * Real.exp (-(r ^ 4 / 8))) := by
      intro r hr
      set u : ℂ := -d + (r : ℂ) * rayDir₁
      have hu_norm : ‖u‖ ≤ 1 + r := by
        calc
          ‖-d + (r : ℂ) * rayDir₁‖ ≤ ‖-d‖ + ‖(r : ℂ) * rayDir₁‖ := norm_add_le _ _
          _ = 1 + r := by simp [d, hd, norm_rayDir₁, Real.norm_of_nonneg hr.le]
      rw [norm_mul, norm_mul, norm_rayDir₁, one_mul, norm_pow, Complex.norm_exp]
      have hre : (saddleDeltaPhi T Z u).re ≤ -(s ^ 4 / 8) - r ^ 4 / 8 := by
        have hre1 : (saddleDeltaPhi T Z u).re =
            s ^ 4 * (I * (6 * w₂ ^ 2 * u ^ 2 + 4 * w₂ * u ^ 3 + u ^ 4)).re -
            (I * (T : ℂ) * (s : ℂ) ^ 2 * (2 * w₂ * u + u ^ 2)).re := by
          simp only [saddleDeltaPhi, sub_re, s, θ, w₂]
          congr 1
          have hsc : (saddleScale Z : ℂ) ^ 4 = ((saddleScale Z ^ 4 : ℝ) : ℂ) := by push_cast; rfl
          rw [hsc, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        rw [hre1]
        have hdg := left_ray_re_le hθ hr.le
        dsimp only at hdg
        have hTterm : -(I * (T : ℂ) * (s : ℂ) ^ 2 * (2 * w₂ * u + u ^ 2)).re ≤
            |T| * s ^ 2 * (8 * (1 + r ^ 4)) := by
          refine le_trans (neg_le_abs _) (le_trans (Complex.abs_re_le_norm _) ?_)
          rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : ‖2 * w₂ * u + u ^ 2‖ ≤ 2 * (1 + r) + (1 + r) ^ 2 := by
            calc
              ‖2 * w₂ * u + u ^ 2‖ ≤ ‖2 * w₂ * u‖ + ‖u ^ 2‖ := norm_add_le _ _
              _ = 2 * ‖u‖ + ‖u‖ ^ 2 := by simp [w₂, hw2]
              _ ≤ 2 * (1 + r) + (1 + r) ^ 2 := by nlinarith [norm_nonneg u]
          have h2 : 2 * (1 + r) + (1 + r) ^ 2 ≤ 8 * (1 + r ^ 4) := by
            have : 0 ≤ (r - 1) ^ 2 := sq_nonneg _
            have : 0 ≤ (r ^ 2 - 1) ^ 2 := sq_nonneg _
            nlinarith [hr.le]
          linarith
        have h8 : |T| * s ^ 2 * (8 * (1 + r ^ 4)) ≤ (s ^ 4 / 8) * (1 + r ^ 4) := by
          have : 8 * |T| ≤ s ^ 2 / 8 := by linarith [abs_nonneg T]
          have : 0 ≤ s ^ 2 * (1 + r ^ 4) := by positivity
          nlinarith
        have hs2_ge1 : 1 ≤ s ^ 2 := by nlinarith
        have hs41 : 1 ≤ s ^ 4 := by nlinarith
        have hs4nn : 0 ≤ s ^ 4 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hdg hs4nn, pow_nonneg hr.le 4]
      have hpow : ‖u‖ ^ m ≤ (1 + r) ^ m := pow_le_pow_left₀ (norm_nonneg u) hu_norm m
      have hexp : Real.exp (saddleDeltaPhi T Z u).re ≤ Real.exp (-(s ^ 4 / 8)) * Real.exp (-(r ^ 4 / 8)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      calc
        ‖u‖ ^ m * Real.exp (saddleDeltaPhi T Z u).re
          ≤ (1 + r) ^ m * (Real.exp (-(s ^ 4 / 8)) * Real.exp (-(r ^ 4 / 8))) :=
            mul_le_mul hpow hexp (Real.exp_pos _).le (pow_nonneg (by linarith [hr.le]) m)
        _ = Real.exp (-(s ^ 4 / 8)) * ((1 + r) ^ m * Real.exp (-(r ^ 4 / 8))) := by ring
    have hint_dom := (integrableOn_pow_mul_exp_neg_eighth_quartic m).const_mul (Real.exp (-(s ^ 4 / 8)))
    have hint_L : IntegrableOn (fun r : ℝ =>
        rayDir₁ * (-d + (r : ℂ) * rayDir₁) ^ m * exp (saddleDeltaPhi T Z (-d + (r : ℂ) * rayDir₁)))
        (Ioi (0 : ℝ)) := by
      have hcont_L : Continuous (fun r : ℝ =>
          rayDir₁ * (-d + (r : ℂ) * rayDir₁) ^ m * exp (saddleDeltaPhi T Z (-d + (r : ℂ) * rayDir₁))) := by
        unfold saddleDeltaPhi
        fun_prop
      refine hint_dom.mono' hcont_L.aestronglyMeasurable ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
      exact hpt r hr
    unfold triangleLeft
    rw [norm_neg]
    calc
      ‖∫ r in Ioi (0 : ℝ),
          rayDir₁ * (-d + (r : ℂ) * rayDir₁) ^ m * exp (saddleDeltaPhi T Z (-d + (r : ℂ) * rayDir₁))‖
        ≤ ∫ r in Ioi (0 : ℝ),
          ‖rayDir₁ * (-d + (r : ℂ) * rayDir₁) ^ m * exp (saddleDeltaPhi T Z (-d + (r : ℂ) * rayDir₁))‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ r in Ioi (0 : ℝ),
          Real.exp (-(s ^ 4 / 8)) * ((1 + r) ^ m * Real.exp (-(r ^ 4 / 8))) :=
        setIntegral_mono_on hint_L.norm hint_dom measurableSet_Ioi hpt
      _ = I_ray * Real.exp (-(s ^ 4 / 8)) := by rw [integral_const_mul, mul_comm]
      _ ≤ K * Real.exp (-(s ^ 4 / 8)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma norm_cexp_sub_one_le (z : ℂ) : ‖exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have hftc : exp z - 1 = ∫ t : ℝ in (0 : ℝ)..1, z * exp ((t : ℂ) * z) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => exp ((t : ℂ) * z))
      (f' := fun t : ℝ => z * exp ((t : ℂ) * z))
      (fun t _ => by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * z) z t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
        have h2 := h1.cexp
        simpa [mul_comm] using h2)
      ((by fun_prop : Continuous (fun t : ℝ => z * exp ((t : ℂ) * z))).intervalIntegrable 0 1)
    simpa using h.symm
  rw [hftc]
  have hle : ‖∫ t : ℝ in (0 : ℝ)..1, z * exp ((t : ℂ) * z)‖ ≤ (‖z‖ * Real.exp ‖z‖) * |(1 : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_mul, Complex.norm_exp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg z)
      refine le_trans (Complex.re_le_norm _) ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      nlinarith [ht.2, norm_nonneg z]
  simpa using hle

private lemma saddleDeltaPhi_exp_norm_le (T : ℝ) {Z : ℂ}
    (hs2 : 64 * (|T| + 1) ≤ saddleScale Z ^ 2) {x : ℝ} (hx : |x| ≤ saddleScale Z ^ 2) :
    ‖exp (saddleDeltaPhi T Z (((x / saddleScale Z ^ 2 : ℝ) : ℂ) * saddleD (Complex.arg Z)))‖ ≤
      Real.exp (4 * T ^ 2) * Real.exp (-(x ^ 2 / 2)) := by
  set s : ℝ := saddleScale Z
  set θ : ℝ := Complex.arg Z
  set w₂ : ℂ := saddleW2 θ
  set d : ℂ := saddleD θ
  have hs_pos : 0 < s := by
    have h1 : (0 : ℝ) < 64 * (|T| + 1) := by positivity
    have h2 : 0 < s ^ 2 := lt_of_lt_of_le h1 hs2
    have hsnn : 0 ≤ s := Real.rpow_nonneg (by positivity) _
    exact lt_of_le_of_ne hsnn (fun h => by rw [← h] at h2; norm_num at h2)
  obtain ⟨hw2, hd, _, _, _, _, _, _⟩ := saddle_geom θ
  rw [Complex.norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  set t : ℝ := x / s ^ 2
  have habs : |t| ≤ 1 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hs_pos), div_le_one (sq_pos_of_pos hs_pos)]
    exact hx
  have hre1 : (saddleDeltaPhi T Z ((t : ℂ) * d)).re =
      s ^ 4 * (I * (6 * w₂ ^ 2 * ((t : ℂ) * d) ^ 2 +
        4 * w₂ * ((t : ℂ) * d) ^ 3 + ((t : ℂ) * d) ^ 4)).re -
      (I * (T : ℂ) * (s : ℂ) ^ 2 * (2 * w₂ * ((t : ℂ) * d) + ((t : ℂ) * d) ^ 2)).re := by
    simp only [saddleDeltaPhi, sub_re, s, θ, w₂]
    congr 1
    have hsc : (saddleScale Z : ℂ) ^ 4 = ((saddleScale Z ^ 4 : ℝ) : ℂ) := by push_cast; rfl
    rw [hsc, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [hre1]
  have hdg : (I * (6 * w₂ ^ 2 * ((t : ℂ) * d) ^ 2 +
      4 * w₂ * ((t : ℂ) * d) ^ 3 + ((t : ℂ) * d) ^ 4)).re ≤ -t ^ 2 :=
    middle_seg_re_le θ t habs
  have hTterm : -(I * (T : ℂ) * (s : ℂ) ^ 2 *
      (2 * w₂ * ((t : ℂ) * d) + ((t : ℂ) * d) ^ 2)).re ≤
      2 * |T| * s ^ 2 * |t| + |T| * s ^ 2 * t ^ 2 := by
    have h1 : -(I * (T : ℂ) * (s : ℂ) ^ 2 *
        (2 * w₂ * ((t : ℂ) * d) + ((t : ℂ) * d) ^ 2)).re ≤
        |T| * s ^ 2 * (2 * |t| + t ^ 2) := by
      refine le_trans (neg_le_abs _) (le_trans (Complex.abs_re_le_norm _) ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc
        ‖2 * w₂ * ((t : ℂ) * d) + ((t : ℂ) * d) ^ 2‖
          ≤ ‖2 * w₂ * ((t : ℂ) * d)‖ + ‖((t : ℂ) * d) ^ 2‖ := norm_add_le _ _
        _ = 2 * |t| + t ^ 2 := by simp [w₂, d, hw2, hd, sq_abs]
    linarith [show |T| * s ^ 2 * (2 * |t| + t ^ 2) = 2 * |T| * s ^ 2 * |t| + |T| * s ^ 2 * t ^ 2 by ring]
  have hcs : 2 * |T| * s ^ 2 * |t| ≤ s ^ 4 * t ^ 2 / 4 + 4 * T ^ 2 := by
    have hsq : 0 ≤ s ^ 4 * |t| ^ 2 / 4 - 2 * |T| * s ^ 2 * |t| + 4 * |T| ^ 2 := by
      have := sq_nonneg (s ^ 2 * |t| / 2 - 2 * |T|)
      nlinarith
    rw [sq_abs, sq_abs] at hsq
    linarith
  have hT2 : |T| * s ^ 2 * t ^ 2 ≤ s ^ 4 * t ^ 2 / 4 := by
    have h1 : |T| ≤ s ^ 2 / 4 := by linarith [abs_nonneg T]
    have h2 : |T| * (s ^ 2 * t ^ 2) ≤ (s ^ 2 / 4) * (s ^ 2 * t ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith [show (s ^ 2 / 4) * (s ^ 2 * t ^ 2) = s ^ 4 * t ^ 2 / 4 by ring,
      show |T| * (s ^ 2 * t ^ 2) = |T| * s ^ 2 * t ^ 2 by ring]
  have hst : s ^ 4 * t ^ 2 = x ^ 2 := by
    simp only [t]; field_simp [hs_pos.ne']
  have hs4_hdg : s ^ 4 * (I * (6 * w₂ ^ 2 * ((t : ℂ) * d) ^ 2 +
      4 * w₂ * ((t : ℂ) * d) ^ 3 + ((t : ℂ) * d) ^ 4)).re ≤ -(s ^ 4 * t ^ 2) := by
    have := mul_le_mul_of_nonneg_left hdg (show (0 : ℝ) ≤ s ^ 4 by positivity)
    linarith
  linarith

private lemma mid_tail_bound {T A c_gauss : ℝ} {Z : ℂ} (hA1 : 1 ≤ A)
    (hA_le_s2 : A ≤ saddleScale Z ^ 2) (hs2 : 64 * (|T| + 1) ≤ saddleScale Z ^ 2)
    (hA_tail : ∫ x in Ioi A, Real.exp (-(x ^ 2 / 2)) < c_gauss / (16 * Real.exp (4 * T ^ 2))) :
    ‖(∫ x : ℝ in (-(saddleScale Z ^ 2))..(saddleScale Z ^ 2),
        exp (saddleDeltaPhi T Z (((x / saddleScale Z ^ 2 : ℝ) : ℂ) * saddleD (Complex.arg Z)))) -
      (∫ x : ℝ in (-A)..A,
        exp (saddleDeltaPhi T Z (((x / saddleScale Z ^ 2 : ℝ) : ℂ) * saddleD (Complex.arg Z))))‖ ≤
      c_gauss / 8 := by
  set s : ℝ := saddleScale Z
  set d : ℂ := saddleD (Complex.arg Z)
  have hcont : Continuous (fun x : ℝ => exp (saddleDeltaPhi T Z (((x / s ^ 2 : ℝ) : ℂ) * d))) := by
    unfold saddleDeltaPhi
    fun_prop
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-(s ^ 2)) (-A))
    (hcont.intervalIntegrable (μ := volume) (-A) A)).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-(s ^ 2)) A)
    (hcont.intervalIntegrable (μ := volume) A (s ^ 2))).symm
  have hsub : (∫ x : ℝ in (-(s ^ 2))..(s ^ 2), exp (saddleDeltaPhi T Z (((x / s ^ 2 : ℝ) : ℂ) * d))) -
      (∫ x : ℝ in (-A)..A, exp (saddleDeltaPhi T Z (((x / s ^ 2 : ℝ) : ℂ) * d))) =
      (∫ x : ℝ in (-(s ^ 2))..(-A), exp (saddleDeltaPhi T Z (((x / s ^ 2 : ℝ) : ℂ) * d))) +
      (∫ x : ℝ in A..(s ^ 2), exp (saddleDeltaPhi T Z (((x / s ^ 2 : ℝ) : ℂ) * d))) := by
    linear_combination hsplit2 + hsplit1
  rw [hsub]
  have htail_bound : Real.exp (4 * T ^ 2) * ∫ x in Ioc A (s ^ 2), Real.exp (-(x ^ 2 / 2)) ≤ c_gauss / 16 := by
    have h2 : (∫ x in Ioc A (s ^ 2), Real.exp (-(x ^ 2 / 2))) ≤ ∫ x in Ioi A, Real.exp (-(x ^ 2 / 2)) := by
      refine setIntegral_mono_set ?_ (Eventually.of_forall fun x => (Real.exp_pos _).le)
        (Eventually.of_forall fun _ hx => hx.1)
      exact (by simpa using integrable_pow_mul_exp_neg_half_sq 0 :
        Integrable (fun x : ℝ => Real.exp (-(x ^ 2 / 2)))).integrableOn
    have h3 : Real.exp (4 * T ^ 2) * ∫ x in Ioi A, Real.exp (-(x ^ 2 / 2)) ≤ c_gauss / 16 := by
      have hlt := mul_lt_mul_of_pos_left hA_tail (Real.exp_pos (4 * T ^ 2))
      have hcalc : Real.exp (4 * T ^ 2) * (c_gauss / (16 * Real.exp (4 * T ^ 2))) = c_gauss / 16 := by
        field_simp [(Real.exp_pos (4 * T ^ 2)).ne']
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) h3
  have hpos_part : ‖∫ x : ℝ in A..(s ^ 2), exp (saddleDeltaPhi T Z (((x / s ^ 2 : ℝ) : ℂ) * d))‖ ≤ c_gauss / 16 := by
    have h1 : ‖∫ x : ℝ in A..(s ^ 2), exp (saddleDeltaPhi T Z (((x / s ^ 2 : ℝ) : ℂ) * d))‖ ≤
        ∫ x : ℝ in A..(s ^ 2), Real.exp (4 * T ^ 2) * Real.exp (-(x ^ 2 / 2)) :=
      intervalIntegral.norm_integral_le_of_norm_le hA_le_s2
        (by
          filter_upwards with x hx
          exact saddleDeltaPhi_exp_norm_le T hs2 (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩))
        ((by fun_prop : Continuous (fun x : ℝ => Real.exp (4 * T ^ 2) * Real.exp (-(x ^ 2 / 2)))).intervalIntegrable A (s ^ 2))
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (f := fun x : ℝ => Real.exp (-(x ^ 2 / 2))) hA_le_s2] at h1
    exact le_trans h1 htail_bound
  have hneg_part : ‖∫ x : ℝ in (-(s ^ 2))..(-A), exp (saddleDeltaPhi T Z (((x / s ^ 2 : ℝ) : ℂ) * d))‖ ≤ c_gauss / 16 := by
    have h1 : ‖∫ x : ℝ in (-(s ^ 2))..(-A), exp (saddleDeltaPhi T Z (((x / s ^ 2 : ℝ) : ℂ) * d))‖ ≤
        ∫ x : ℝ in (-(s ^ 2))..(-A), Real.exp (4 * T ^ 2) * Real.exp (-(x ^ 2 / 2)) :=
      intervalIntegral.norm_integral_le_of_norm_le (by linarith)
        (by
          filter_upwards with x hx
          exact saddleDeltaPhi_exp_norm_le T hs2 (abs_le.mpr ⟨hx.1.le, by linarith [hx.2]⟩))
        ((by fun_prop : Continuous (fun x : ℝ => Real.exp (4 * T ^ 2) * Real.exp (-(x ^ 2 / 2)))).intervalIntegrable (-(s ^ 2)) (-A))
    have hsym : (∫ x : ℝ in (-(s ^ 2))..(-A), Real.exp (4 * T ^ 2) * Real.exp (-(x ^ 2 / 2))) =
        ∫ x : ℝ in A..(s ^ 2), Real.exp (4 * T ^ 2) * Real.exp (-(x ^ 2 / 2)) := by
      have := intervalIntegral.integral_comp_neg
        (f := fun x : ℝ => Real.exp (4 * T ^ 2) * Real.exp (-(x ^ 2 / 2))) (a := A) (b := s ^ 2)
      simpa [neg_sq] using this.symm
    rw [hsym, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (f := fun x : ℝ => Real.exp (-(x ^ 2 / 2))) hA_le_s2] at h1
    exact le_trans h1 htail_bound
  exact le_trans (norm_add_le _ _) (by linarith)

private lemma gauss_tail_bound {T A c_gauss : ℝ} (hA1 : 1 ≤ A)
    (hA_tail : ∫ x in Ioi A, Real.exp (-(x ^ 2 / 2)) < c_gauss / (16 * Real.exp (4 * T ^ 2)))
    {γ : ℂ} (hγ_norm : ‖γ‖ = 2 * |T|) :
    ‖(∫ x : ℝ, exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ))) -
      (∫ x : ℝ in (-A)..A, exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ)))‖ ≤ c_gauss / 8 := by
  have hpt_G : ∀ x : ℝ, ‖exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ))‖ ≤
      Real.exp (4 * T ^ 2) * Real.exp (-(x ^ 2 / 2)) := by
    intro x
    rw [Complex.norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [add_re]
    have hneg : ((-6 : ℂ) * (x : ℂ) ^ 2).re = -6 * x ^ 2 := by
      have : (-6 : ℂ) * (x : ℂ) ^ 2 = ((-6 * x ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, ofReal_re]
    have hγx : (γ * (x : ℂ)).re ≤ 2 * |T| * |x| := by
      refine le_trans (Complex.re_le_norm _) ?_
      rw [norm_mul, hγ_norm, Complex.norm_real, Real.norm_eq_abs]
    have hcs : 2 * |T| * |x| ≤ x ^ 2 / 4 + 4 * T ^ 2 := by
      have hsq : 0 ≤ |x| ^ 2 / 4 - 2 * |T| * |x| + 4 * |T| ^ 2 := by
        have := sq_nonneg (|x| / 2 - 2 * |T|)
        nlinarith
      rw [sq_abs, sq_abs] at hsq
      linarith
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    linarith
  have hint_G : Integrable (fun x : ℝ => exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ))) := by
    have hdom := (by simpa using integrable_pow_mul_exp_neg_half_sq 0 :
      Integrable (fun x : ℝ => Real.exp (-(x ^ 2 / 2)))).const_mul (Real.exp (4 * T ^ 2))
    exact hdom.mono' (by fun_prop : Continuous (fun x : ℝ =>
      exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ)))).aestronglyMeasurable (Eventually.of_forall hpt_G)
  have hsplit_univ : (univ : Set ℝ) = (Iic (-A) ∪ Ioc (-A) A) ∪ Ioi A := by
    rw [Iic_union_Ioc_eq_Iic (by linarith : -A ≤ A), Iic_union_Ioi]
  have hdisj1 : Disjoint (Iic (-A)) (Ioc (-A) A) := Iic_disjoint_Ioc le_rfl
  have hdisj2 : Disjoint (Iic (-A) ∪ Ioc (-A) A) (Ioi A) := by
    rw [Iic_union_Ioc_eq_Iic (by linarith : -A ≤ A)]
    exact Iic_disjoint_Ioi le_rfl
  have hsub_G : (∫ x : ℝ, exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ))) -
      ∫ x : ℝ in (-A)..A, exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ)) =
      (∫ x in Iic (-A), exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ))) +
      (∫ x in Ioi A, exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ))) := by
    have hG_split : (∫ x : ℝ, exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ))) =
        (∫ x in Iic (-A), exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ))) +
        (∫ x in Ioc (-A) A, exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ))) +
        (∫ x in Ioi A, exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ))) := by
      rw [← setIntegral_univ, hsplit_univ,
        setIntegral_union hdisj2 measurableSet_Ioi hint_G.integrableOn hint_G.integrableOn,
        setIntegral_union hdisj1 measurableSet_Ioc hint_G.integrableOn hint_G.integrableOn]
    rw [hG_split, intervalIntegral.integral_of_le (by linarith : -A ≤ A)]
    ring
  rw [hsub_G]
  have hdom_int : Integrable (fun x : ℝ => Real.exp (4 * T ^ 2) * Real.exp (-(x ^ 2 / 2))) :=
    (by simpa using integrable_pow_mul_exp_neg_half_sq 0 :
      Integrable (fun x : ℝ => Real.exp (-(x ^ 2 / 2)))).const_mul (Real.exp (4 * T ^ 2))
  have hr_le : ‖∫ x in Ioi A, exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ))‖ ≤ c_gauss / 16 := by
    calc
      ‖∫ x in Ioi A, exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ))‖
        ≤ ∫ x in Ioi A, ‖exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi A, Real.exp (4 * T ^ 2) * Real.exp (-(x ^ 2 / 2)) :=
          setIntegral_mono_on hint_G.norm.integrableOn hdom_int.integrableOn measurableSet_Ioi
            fun x _ => hpt_G x
      _ = Real.exp (4 * T ^ 2) * ∫ x in Ioi A, Real.exp (-(x ^ 2 / 2)) := integral_const_mul _ _
      _ ≤ c_gauss / 16 := by
          have hlt := mul_lt_mul_of_pos_left hA_tail (Real.exp_pos (4 * T ^ 2))
          have hcalc : Real.exp (4 * T ^ 2) * (c_gauss / (16 * Real.exp (4 * T ^ 2))) = c_gauss / 16 := by
            field_simp [(Real.exp_pos (4 * T ^ 2)).ne']
          linarith
  have hl_le : ‖∫ x in Iic (-A), exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ))‖ ≤ c_gauss / 16 := by
    have hsym : (∫ x in Iic (-A), Real.exp (4 * T ^ 2) * Real.exp (-(x ^ 2 / 2))) =
        ∫ x in Ioi A, Real.exp (4 * T ^ 2) * Real.exp (-(x ^ 2 / 2)) := by
      have h1 := integral_comp_neg_Ioi A
        (fun x : ℝ => Real.exp (4 * T ^ 2) * Real.exp (-(x ^ 2 / 2)))
      simpa [neg_sq] using h1.symm
    calc
      ‖∫ x in Iic (-A), exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ))‖
        ≤ ∫ x in Iic (-A), ‖exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Iic (-A), Real.exp (4 * T ^ 2) * Real.exp (-(x ^ 2 / 2)) :=
          setIntegral_mono_on hint_G.norm.integrableOn hdom_int.integrableOn measurableSet_Iic
            fun x _ => hpt_G x
      _ = Real.exp (4 * T ^ 2) * ∫ x in Ioi A, Real.exp (-(x ^ 2 / 2)) := by
          rw [hsym, integral_const_mul]
      _ ≤ c_gauss / 16 := by
          have hlt := mul_lt_mul_of_pos_left hA_tail (Real.exp_pos (4 * T ^ 2))
          have hcalc : Real.exp (4 * T ^ 2) * (c_gauss / (16 * Real.exp (4 * T ^ 2))) = c_gauss / 16 := by
            field_simp [(Real.exp_pos (4 * T ^ 2)).ne']
          linarith
  exact le_trans (norm_add_le _ _) (by linarith)

private lemma triangle_zero_lower_bound (T : ℝ) :
    ∃ (S₀ c₀ : ℝ), 1 ≤ S₀ ∧ 0 < c₀ ∧ ∀ {Z : ℂ}, 0 ≤ Z.im →
      S₀ ≤ saddleScale Z →
      c₀ * saddleScale Z ^ (-2 : ℤ) ≤
        ‖triangleMid 0 T Z + triangleRight 0 T Z + triangleLeft 0 T Z‖ := by
  set c_gauss : ℝ := Real.sqrt (Real.pi / 6) * Real.exp (-(T ^ 2 / 6))
  have hc_pos : 0 < c_gauss := by positivity
  obtain ⟨K₀, hK₀_nn, hK₀⟩ := triangle_pieces_upper_bounds 0 T
  have htail_tend : Tendsto (fun A : ℝ =>
      ∫ x in Ioi A, Real.exp (-(x ^ 2 / 2))) atTop (nhds 0) := by
    have hint : Integrable (fun x : ℝ => Real.exp (-(x ^ 2 / 2))) := by
      simpa using integrable_pow_mul_exp_neg_half_sq 0
    have h1 := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint.integrableOn tendsto_id
    have hrew : ∀ A : ℝ, 0 ≤ A →
        (∫ x in Ioi A, Real.exp (-(x ^ 2 / 2))) =
          (∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ 2 / 2))) -
            ∫ x : ℝ in (0 : ℝ)..A, Real.exp (-(x ^ 2 / 2)) := by
      intro A hA
      have hsplit : Ioi (0 : ℝ) = Ioc 0 A ∪ Ioi A := (Ioc_union_Ioi_eq_Ioi hA).symm
      rw [hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.integrableOn.mono_set Ioc_subset_Ioi_self) (hint.integrableOn.mono_set (Ioi_subset_Ioi hA)),
        intervalIntegral.integral_of_le hA]
      ring
    have hsub := (tendsto_const_nhds (x := ∫ x in Ioi (0 : ℝ), Real.exp (-(x ^ 2 / 2)))).sub h1
    rw [sub_self] at hsub
    exact hsub.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA; exact (hrew A hA).symm)
  have hA_ev := htail_tend.eventually (Iio_mem_nhds (show 0 < c_gauss / (16 * Real.exp (4 * T ^ 2)) by positivity))
  rw [Filter.eventually_atTop] at hA_ev
  obtain ⟨A₀, hA₀⟩ := hA_ev
  set A : ℝ := max A₀ 1
  have hA1 : 1 ≤ A := le_max_right _ _
  have hA_tail : ∫ x in Ioi A, Real.exp (-(x ^ 2 / 2)) < c_gauss / (16 * Real.exp (4 * T ^ 2)) :=
    hA₀ A (le_max_left _ _)
  set C_E : ℝ := 4 * A ^ 3 + A ^ 4 + |T| * A ^ 2
  have hCE_nn : 0 ≤ C_E := by positivity
  set M_err : ℝ := 2 * A * C_E * Real.exp (2 * |T| * A + 1)
  set S₁ : ℝ := max (max (max 1 (Real.sqrt (64 * (|T| + 1)))) (Real.sqrt A))
    (max (Real.sqrt (C_E + 1)) (max (Real.sqrt (8 * M_err / c_gauss + 1))
      (Real.sqrt (16 * (K₀ + 1) * 8 / c_gauss + 1))))
  have hS₁1 : 1 ≤ S₁ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨S₁, c_gauss / 2, hS₁1, by positivity, fun {Z} hZim hs => ?_⟩
  set s : ℝ := saddleScale Z
  set θ : ℝ := Complex.arg Z
  set w₂ : ℂ := saddleW2 θ
  set d : ℂ := saddleD θ
  have hs1 : 1 ≤ s := le_trans hS₁1 hs
  have hs_pos : 0 < s := by linarith
  have hs2_64 : 64 * (|T| + 1) ≤ s ^ 2 := by
    have hle : Real.sqrt (64 * (|T| + 1)) ≤ s :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hs))
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 64 * (|T| + 1) by positivity)
    nlinarith [Real.sqrt_nonneg (64 * (|T| + 1))]
  have hA_le_s2 : A ≤ s ^ 2 := by
    have hle : Real.sqrt A ≤ s :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hs)
    have hsq := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ A)
    nlinarith [Real.sqrt_nonneg A]
  have hCE_le_s2 : C_E ≤ s ^ 2 := by
    have hle : Real.sqrt (C_E + 1) ≤ s :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hs)
    have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ C_E + 1)
    nlinarith [Real.sqrt_nonneg (C_E + 1)]
  have hMerr_le : M_err / s ^ 2 ≤ c_gauss / 8 := by
    have hle : Real.sqrt (8 * M_err / c_gauss + 1) ≤ s :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hs))
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 8 * M_err / c_gauss + 1 by positivity)
    have h8 : 8 * M_err / c_gauss ≤ s ^ 2 := by
      nlinarith [Real.sqrt_nonneg (8 * M_err / c_gauss + 1)]
    have h8' : 8 * M_err ≤ s ^ 2 * c_gauss := (div_le_iff₀ hc_pos).mp h8
    rw [div_le_div_iff₀ (sq_pos_of_pos hs_pos) (by norm_num)]
    linarith
  have hK_tail : 2 * K₀ * s ^ 2 * Real.exp (-(s ^ 4 / 8)) ≤ c_gauss / 8 := by
    have hexp := exp_neg_le_inv_pow 1 (show (0 : ℝ) < s ^ 4 / 8 by positivity)
    simp only [Nat.factorial_one, Nat.cast_one, pow_one] at hexp
    have hexp' : s ^ 2 * Real.exp (-(s ^ 4 / 8)) ≤ 8 / s ^ 2 := by
      calc
        s ^ 2 * Real.exp (-(s ^ 4 / 8)) ≤ s ^ 2 * (1 / (s ^ 4 / 8)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 8 / s ^ 2 := by field_simp [hs_pos.ne']
    have hle : Real.sqrt (16 * (K₀ + 1) * 8 / c_gauss + 1) ≤ s :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hs))
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 16 * (K₀ + 1) * 8 / c_gauss + 1 by positivity)
    have h16 : 16 * (K₀ + 1) * 8 / c_gauss ≤ s ^ 2 := by
      nlinarith [Real.sqrt_nonneg (16 * (K₀ + 1) * 8 / c_gauss + 1)]
    have h16' : 16 * (K₀ + 1) * 8 ≤ s ^ 2 * c_gauss := (div_le_iff₀ hc_pos).mp h16
    have hmul : 2 * K₀ * (s ^ 2 * Real.exp (-(s ^ 4 / 8))) ≤ 2 * K₀ * (8 / s ^ 2) :=
      mul_le_mul_of_nonneg_left hexp' (by positivity)
    have hfinal : 2 * K₀ * (8 / s ^ 2) ≤ c_gauss / 8 := by
      have : 2 * K₀ * (8 / s ^ 2) = 16 * K₀ / s ^ 2 := by ring
      rw [this, div_le_div_iff₀ (sq_pos_of_pos hs_pos) (by norm_num)]
      linarith
    linarith
  obtain ⟨_, hRight_le, hLeft_le⟩ := hK₀ hZim hs2_64
  obtain ⟨hw2, hd, _, hprod, _, _, _, _⟩ := saddle_geom θ
  set γ : ℂ := -2 * I * (T : ℂ) * w₂ * d
  have hγ_norm : ‖γ‖ = 2 * |T| := by
    simp [γ, w₂, d, hw2, hd]
  set G₀ : ℂ := ∫ x : ℝ, exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ))
  have hG₀_val : G₀ = ((Real.pi : ℂ) / 6) ^ (1 / 2 : ℂ) * exp (γ ^ 2 / 24) := by
    have h := integral_cexp_quadratic (b := (-6 : ℂ)) (by norm_num) γ 0
    have harg : -(γ ^ 2 / -(4 * (6 : ℂ))) = γ ^ 2 / 24 := by ring
    simpa [G₀, harg] using h
  have hG₀_norm : c_gauss ≤ ‖G₀‖ := by
    rw [hG₀_val, norm_mul, Complex.norm_exp]
    have hsqrt : ‖((Real.pi : ℂ) / 6) ^ (1 / 2 : ℂ)‖ = Real.sqrt (Real.pi / 6) := by
      have hpos : 0 ≤ Real.pi / 6 := by positivity
      have hcast : ((Real.pi : ℂ) / 6) = ((Real.pi / 6 : ℝ) : ℂ) := by push_cast; rfl
      have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, h12, ← Complex.ofReal_cpow hpos, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hpos _), Real.sqrt_eq_rpow]
    rw [hsqrt]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
    have hre_ge : -(‖γ ^ 2 / 24‖) ≤ (γ ^ 2 / 24).re := by
      have := Complex.abs_re_le_norm (γ ^ 2 / 24)
      exact neg_le_of_abs_le this
    have hnorm24 : ‖γ ^ 2 / 24‖ = T ^ 2 / 6 := by
      rw [norm_div, norm_pow, hγ_norm]
      have h24 : ‖(24 : ℂ)‖ = 24 := by norm_num
      rw [h24, mul_pow, sq_abs]
      ring
    linarith
  let E : ℝ → ℂ := fun x =>
    (4 * I * w₂ * d ^ 3) * (x : ℂ) ^ 3 / (s : ℂ) ^ 2 +
    (I * d ^ 4) * (x : ℂ) ^ 4 / (s : ℂ) ^ 4 -
    (I * (T : ℂ) * d ^ 2) * (x : ℂ) ^ 2 / (s : ℂ) ^ 2
  have hΔφ_sub : ∀ x : ℝ, saddleDeltaPhi T Z (((x / s ^ 2 : ℝ) : ℂ) * d) =
      (-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ) + E x := by
    intro x
    have hsne : (saddleScale Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    simp only [saddleDeltaPhi, γ, E, s, θ, w₂]
    have h1 : (saddleScale Z : ℂ) ^ 4 * (I * (6 * saddleW2 (Complex.arg Z) ^ 2 *
        (((x / saddleScale Z ^ 2 : ℝ) : ℂ) * d) ^ 2)) =
        (-6 : ℂ) * (x : ℂ) ^ 2 := by
      push_cast
      have h2 : (saddleScale Z : ℂ) ^ 4 * (I * (6 * saddleW2 (Complex.arg Z) ^ 2 *
          (((x : ℂ) / (saddleScale Z : ℂ) ^ 2) * d) ^ 2)) =
          6 * (x : ℂ) ^ 2 * (I * saddleW2 (Complex.arg Z) ^ 2 * d ^ 2) := by
        field_simp [hsne]
      rw [h2, show I * saddleW2 (Complex.arg Z) ^ 2 * d ^ 2 = -1 from hprod]
      ring
    have hrest :
        (saddleScale Z : ℂ) ^ 4 * (I * (4 * saddleW2 (Complex.arg Z) *
          (((x : ℂ) / (saddleScale Z : ℂ) ^ 2) * d) ^ 3 +
          (((x : ℂ) / (saddleScale Z : ℂ) ^ 2) * d) ^ 4)) -
        I * (T : ℂ) * (saddleScale Z : ℂ) ^ 2 *
          (2 * saddleW2 (Complex.arg Z) * (((x : ℂ) / (saddleScale Z : ℂ) ^ 2) * d) +
            (((x : ℂ) / (saddleScale Z : ℂ) ^ 2) * d) ^ 2) =
        -2 * I * (T : ℂ) * saddleW2 (Complex.arg Z) * d * (x : ℂ) +
        (4 * I * saddleW2 (Complex.arg Z) * d ^ 3 * (x : ℂ) ^ 3 / (saddleScale Z : ℂ) ^ 2 +
          I * d ^ 4 * (x : ℂ) ^ 4 / (saddleScale Z : ℂ) ^ 4 -
          I * (T : ℂ) * d ^ 2 * (x : ℂ) ^ 2 / (saddleScale Z : ℂ) ^ 2) := by
      field_simp [hsne]
      ring
    push_cast at h1 ⊢
    linear_combination h1 + hrest
  have hMid_scale : (s ^ 2 : ℂ) * (d⁻¹ * triangleMid 0 T Z) =
      ∫ x : ℝ in (-(s ^ 2))..(s ^ 2), exp (saddleDeltaPhi T Z (((x / s ^ 2 : ℝ) : ℂ) * d)) := by
    have hd0 : d ≠ 0 := by
      intro h
      have h1 : ‖d‖ = 1 := hd
      rw [h, norm_zero] at h1
      norm_num at h1
    have hpull : d⁻¹ * triangleMid 0 T Z = ∫ t : ℝ in (-1 : ℝ)..1, exp (saddleDeltaPhi T Z ((t : ℂ) * d)) := by
      unfold triangleMid
      simp only [pow_zero, mul_one, d, θ]
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
    rw [hpull]
    have hsub := intervalIntegral.integral_comp_div
      (f := fun t : ℝ => exp (saddleDeltaPhi T Z ((t : ℂ) * d))) (a := -(s ^ 2)) (b := s ^ 2)
      (sq_pos_of_pos hs_pos).ne'
    have h1 : -(s ^ 2) / s ^ 2 = -1 := by field_simp [hs_pos.ne']
    have h2 : s ^ 2 / s ^ 2 = 1 := by field_simp [hs_pos.ne']
    rw [h1, h2] at hsub
    simpa [Complex.real_smul] using hsub.symm
  have hdiff_core : ‖(∫ x : ℝ in (-A)..A, exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ) + E x)) -
      (∫ x : ℝ in (-A)..A, exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ)))‖ ≤ c_gauss / 8 := by
    rw [← intervalIntegral.integral_sub]
    · have hle : ‖∫ x : ℝ in (-A)..A,
          (exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ) + E x) -
            exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ)))‖ ≤
          ((C_E / s ^ 2) * Real.exp (2 * |T| * A + 1)) * |A - -A| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
          rw [Set.uIoc_of_le (by linarith : -A ≤ A)] at hx
          have hxA : |x| ≤ A := abs_le.mpr ⟨hx.1.le, hx.2⟩
          have hE_norm : ‖E x‖ ≤ C_E / s ^ 2 := by
            have h1 : ‖(4 * I * w₂ * d ^ 3) * (x : ℂ) ^ 3 / (s : ℂ) ^ 2‖ ≤ 4 * A ^ 3 / s ^ 2 := by
              rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_of_nonneg hs_pos.le]
              have h4 : ‖4 * I * w₂ * d ^ 3‖ = 4 := by simp [w₂, d, hw2, hd]
              rw [h4]
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (abs_nonneg x) hxA 3) (by norm_num)) (by positivity)
            have h2 : ‖(I * d ^ 4) * (x : ℂ) ^ 4 / (s : ℂ) ^ 4‖ ≤ A ^ 4 / s ^ 2 := by
              rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_of_nonneg hs_pos.le]
              have h1' : ‖I * d ^ 4‖ = 1 := by simp [d, hd]
              rw [h1', one_mul]
              have hs4 : s ^ 2 ≤ s ^ 4 := by
                have := mul_le_mul_of_nonneg_left (show 1 ≤ s ^ 2 by nlinarith) (sq_nonneg s)
                linarith [show s ^ 2 * s ^ 2 = s ^ 4 by ring]
              calc
                |x| ^ 4 / s ^ 4 ≤ A ^ 4 / s ^ 4 := div_le_div_of_nonneg_right
                  (pow_le_pow_left₀ (abs_nonneg x) hxA 4) (by positivity)
                _ ≤ A ^ 4 / s ^ 2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hs_pos) hs4
            have h3 : ‖(I * (T : ℂ) * d ^ 2) * (x : ℂ) ^ 2 / (s : ℂ) ^ 2‖ ≤ |T| * A ^ 2 / s ^ 2 := by
              rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_of_nonneg hs_pos.le]
              have hT' : ‖I * (T : ℂ) * d ^ 2‖ = |T| := by simp [d, hd]
              rw [hT']
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (abs_nonneg x) hxA 2) (abs_nonneg T)) (by positivity)
            calc
              ‖E x‖ ≤ ‖(4 * I * w₂ * d ^ 3) * (x : ℂ) ^ 3 / (s : ℂ) ^ 2 +
                  (I * d ^ 4) * (x : ℂ) ^ 4 / (s : ℂ) ^ 4‖ +
                  ‖(I * (T : ℂ) * d ^ 2) * (x : ℂ) ^ 2 / (s : ℂ) ^ 2‖ := norm_sub_le _ _
              _ ≤ ‖(4 * I * w₂ * d ^ 3) * (x : ℂ) ^ 3 / (s : ℂ) ^ 2‖ +
                  ‖(I * d ^ 4) * (x : ℂ) ^ 4 / (s : ℂ) ^ 4‖ +
                  ‖(I * (T : ℂ) * d ^ 2) * (x : ℂ) ^ 2 / (s : ℂ) ^ 2‖ := by
                linarith [norm_add_le ((4 * I * w₂ * d ^ 3) * (x : ℂ) ^ 3 / (s : ℂ) ^ 2)
                  ((I * d ^ 4) * (x : ℂ) ^ 4 / (s : ℂ) ^ 4)]
              _ ≤ 4 * A ^ 3 / s ^ 2 + A ^ 4 / s ^ 2 + |T| * A ^ 2 / s ^ 2 := by linarith
              _ = C_E / s ^ 2 := by ring
          have hE_le1 : ‖E x‖ ≤ 1 := le_trans hE_norm ((div_le_one (sq_pos_of_pos hs_pos)).mpr hCE_le_s2)
          have hfac : exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ) + E x) -
              exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ)) =
              exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ)) * (exp (E x) - 1) := by
            rw [exp_add]; ring
          rw [hfac, norm_mul, Complex.norm_exp]
          have ha_re : ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ)).re ≤ 2 * |T| * A := by
            rw [add_re]
            have hneg : ((-6 : ℂ) * (x : ℂ) ^ 2).re = -6 * x ^ 2 := by
              have : (-6 : ℂ) * (x : ℂ) ^ 2 = ((-6 * x ^ 2 : ℝ) : ℂ) := by push_cast; ring
              rw [this, ofReal_re]
            have hγx : (γ * (x : ℂ)).re ≤ 2 * |T| * A := by
              refine le_trans (Complex.re_le_norm _) ?_
              rw [norm_mul, hγ_norm, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left hxA (by positivity)
            have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
            linarith
          calc
            Real.exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ)).re * ‖exp (E x) - 1‖
              ≤ Real.exp (2 * |T| * A) * (‖E x‖ * Real.exp ‖E x‖) :=
                mul_le_mul (Real.exp_le_exp.mpr ha_re) (norm_cexp_sub_one_le (E x))
                  (norm_nonneg _) (Real.exp_pos _).le
            _ ≤ Real.exp (2 * |T| * A) * ((C_E / s ^ 2) * Real.exp 1) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                exact mul_le_mul hE_norm (Real.exp_le_exp.mpr hE_le1) (Real.exp_pos _).le (by positivity)
            _ = (C_E / s ^ 2) * Real.exp (2 * |T| * A + 1) := by
                rw [Real.exp_add]; ring
      have hlen : |A - -A| = 2 * A := by
        rw [sub_neg_eq_add, abs_of_pos (by linarith)]
        ring
      rw [hlen] at hle
      have hcalc : C_E / s ^ 2 * Real.exp (2 * |T| * A + 1) * (2 * A) = M_err / s ^ 2 := by
        simp only [M_err]; ring
      linarith
    · exact (by fun_prop : Continuous (fun x : ℝ =>
        exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ) + E x))).intervalIntegrable (-A) A
    · exact (by fun_prop : Continuous (fun x : ℝ =>
        exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ)))).intervalIntegrable (-A) A
  have hout_mid : ‖(∫ x : ℝ in (-(s ^ 2))..(s ^ 2), exp (saddleDeltaPhi T Z (((x / s ^ 2 : ℝ) : ℂ) * d))) -
      (∫ x : ℝ in (-A)..A, exp (saddleDeltaPhi T Z (((x / s ^ 2 : ℝ) : ℂ) * d)))‖ ≤ c_gauss / 8 :=
    mid_tail_bound hA1 hA_le_s2 hs2_64 hA_tail
  have hout_G : ‖G₀ - ∫ x : ℝ in (-A)..A, exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ))‖ ≤ c_gauss / 8 :=
    gauss_tail_bound hA1 hA_tail hγ_norm
  have hMid_close : ‖(s ^ 2 : ℂ) * (d⁻¹ * triangleMid 0 T Z) - G₀‖ ≤ 3 * c_gauss / 8 := by
    rw [hMid_scale]
    let B₁ : ℂ := (∫ x : ℝ in (-(s ^ 2))..(s ^ 2), exp (saddleDeltaPhi T Z (((x / s ^ 2 : ℝ) : ℂ) * d))) -
      (∫ x : ℝ in (-A)..A, exp (saddleDeltaPhi T Z (((x / s ^ 2 : ℝ) : ℂ) * d)))
    let B₂ : ℂ := (∫ x : ℝ in (-A)..A, exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ) + E x)) -
      (∫ x : ℝ in (-A)..A, exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ)))
    let B₃ : ℂ := G₀ - ∫ x : ℝ in (-A)..A, exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ))
    have hb1 : ‖B₁‖ ≤ c_gauss / 8 := hout_mid
    have hb2 : ‖B₂‖ ≤ c_gauss / 8 := hdiff_core
    have hb3 : ‖B₃‖ ≤ c_gauss / 8 := hout_G
    have hcore_eq : (∫ x : ℝ in (-A)..A, exp (saddleDeltaPhi T Z (((x / s ^ 2 : ℝ) : ℂ) * d))) =
        ∫ x : ℝ in (-A)..A, exp ((-6 : ℂ) * (x : ℂ) ^ 2 + γ * (x : ℂ) + E x) :=
      intervalIntegral.integral_congr fun x _ => by rw [hΔφ_sub x]
    have htri : (∫ x : ℝ in (-(s ^ 2))..(s ^ 2), exp (saddleDeltaPhi T Z (((x / s ^ 2 : ℝ) : ℂ) * d))) - G₀ =
        B₁ + B₂ - B₃ := by
      dsimp only [B₁, B₂, B₃]
      rw [hcore_eq]
      ring
    rw [htri]
    have h1 := norm_sub_le (B₁ + B₂) B₃
    have h2 := norm_add_le B₁ B₂
    linarith
  have hMid_lb : 5 * c_gauss / 8 ≤ s ^ 2 * ‖triangleMid 0 T Z‖ := by
    have hnorm_eq : ‖(s ^ 2 : ℂ) * (d⁻¹ * triangleMid 0 T Z)‖ = s ^ 2 * ‖triangleMid 0 T Z‖ := by
      rw [norm_mul, norm_mul, norm_inv, show ‖d‖ = 1 from hd, inv_one, one_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    have hrev := norm_sub_norm_le G₀ ((s ^ 2 : ℂ) * (d⁻¹ * triangleMid 0 T Z))
    rw [norm_sub_rev, hnorm_eq] at hrev
    linarith
  have hRL_ub : s ^ 2 * ‖triangleRight 0 T Z + triangleLeft 0 T Z‖ ≤ c_gauss / 8 := by
    calc
      s ^ 2 * ‖triangleRight 0 T Z + triangleLeft 0 T Z‖
        ≤ s ^ 2 * (‖triangleRight 0 T Z‖ + ‖triangleLeft 0 T Z‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ s ^ 2 * (K₀ * Real.exp (-(s ^ 4 / 8)) + K₀ * Real.exp (-(s ^ 4 / 8))) :=
        mul_le_mul_of_nonneg_left (add_le_add hRight_le hLeft_le) (by positivity)
      _ = 2 * K₀ * s ^ 2 * Real.exp (-(s ^ 4 / 8)) := by ring
      _ ≤ c_gauss / 8 := hK_tail
  have hcomb : c_gauss / 2 ≤ s ^ 2 * ‖triangleMid 0 T Z + triangleRight 0 T Z + triangleLeft 0 T Z‖ := by
    have hrev : ‖triangleMid 0 T Z‖ - ‖triangleRight 0 T Z + triangleLeft 0 T Z‖ ≤
        ‖triangleMid 0 T Z + triangleRight 0 T Z + triangleLeft 0 T Z‖ := by
      have h := norm_add_le (triangleMid 0 T Z + triangleRight 0 T Z + triangleLeft 0 T Z)
        (-(triangleRight 0 T Z + triangleLeft 0 T Z))
      rw [norm_neg, show (triangleMid 0 T Z + triangleRight 0 T Z + triangleLeft 0 T Z) +
        -(triangleRight 0 T Z + triangleLeft 0 T Z) = triangleMid 0 T Z by ring] at h
      linarith
    have hmul := mul_le_mul_of_nonneg_left hrev (show 0 ≤ s ^ 2 by positivity)
    linarith
  have hzpow : s ^ (-2 : ℤ) = (s ^ 2)⁻¹ := by
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
  rw [hzpow]
  have hs2pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
  rw [← div_eq_mul_inv, div_le_iff₀ hs2pos]
  linarith

theorem pearceyLambda_bounds_upperHalfPlane (T : ℝ) :
    ∃ (R₀ C : ℝ), 1 ≤ R₀ ∧ 0 ≤ C ∧ ∀ Z : ℂ, 0 ≤ Z.im → R₀ ≤ ‖Z‖ →
      pearceyTau (T : ℂ) Z ≠ 0 ∧
      ‖pearceyLambda (T : ℂ) Z‖ ≤ C * ‖Z‖ ^ (1 / 3 : ℝ) ∧
      ‖deriv (pearceyLambda (T : ℂ)) Z‖ ≤ C * ‖Z‖ ^ (-(2 / 3 : ℝ)) ∧
      ‖deriv (deriv (pearceyLambda (T : ℂ))) Z‖ ≤ C * ‖Z‖ ^ (-1 : ℝ) := by
  obtain ⟨S₀, c₀, hS₀1, hc₀_pos, hlb⟩ := triangle_zero_lower_bound T
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := triangle_pieces_upper_bounds 1 T
  obtain ⟨K₂, hK₂_nn, hK₂⟩ := triangle_pieces_upper_bounds 2 T
  obtain ⟨K₃, hK₃_nn, hK₃⟩ := triangle_pieces_upper_bounds 3 T
  set S_min : ℝ := max S₀ (max 1 (Real.sqrt (64 * (|T| + 1))))
  have hS_min1 : 1 ≤ S_min := le_trans (le_max_left _ _) (le_max_right _ _)
  set R₀ : ℝ := max 1 (4 * S_min ^ 3)
  have hR₀1 : 1 ≤ R₀ := le_max_left _ _
  set M₁ : ℝ := (K₁ + 2 * K₁ * (1 * 8)) / c₀
  set M₂ : ℝ := (K₂ + 2 * K₂ * (2 * 8 ^ 2)) / c₀
  set M₃ : ℝ := (K₃ + 2 * K₃ * (2 * 8 ^ 2)) / c₀
  set C : ℝ := max (2 * (1 + M₁))
    (max (2 * (M₂ + M₁ ^ 2) * (4 : ℝ) ^ (2 / 3 : ℝ))
      (2 * (M₃ + 3 * M₂ * M₁ + 2 * M₁ ^ 3) * 4))
  have hCnn : 0 ≤ C := by
    have hM1 : 0 ≤ M₁ := by positivity
    exact le_trans (by positivity : (0 : ℝ) ≤ 2 * (1 + M₁)) (le_max_left _ _)
  refine ⟨R₀, C, hR₀1, hCnn, fun Z hZim hZR => ?_⟩
  have hZne : Z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hZR
    linarith
  set R : ℝ := ‖Z‖
  have hRpos : 0 < R := by linarith
  set s : ℝ := saddleScale Z
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (by positivity) _
  have hs3 : 4 * s ^ 3 = R := by
    have hpow : s ^ 3 = R / 4 := by
      have : s ^ 3 = ((R / 4) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) := by
        simp only [s, saddleScale, R]
        norm_cast
      rw [this, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hs_ge_Smin : S_min ≤ s := by
    have h4 : 4 * S_min ^ 3 ≤ 4 * s ^ 3 := by
      rw [hs3]
      exact le_trans (le_max_right _ _) hZR
    have h3 : S_min ^ 3 ≤ s ^ 3 := by linarith
    by_contra hlt
    push Not at hlt
    have hs2_lt : s ^ 2 < S_min ^ 2 := by nlinarith
    have hs3_lt : s ^ 3 < S_min ^ 3 := by nlinarith [sq_nonneg s, sq_nonneg S_min]
    linarith
  have hs1 : 1 ≤ s := le_trans hS_min1 hs_ge_Smin
  have hs_S0 : S₀ ≤ s := le_trans (le_max_left _ _) hs_ge_Smin
  have hs2_64 : 64 * (|T| + 1) ≤ s ^ 2 := by
    have hle : Real.sqrt (64 * (|T| + 1)) ≤ s :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hs_ge_Smin)
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 64 * (|T| + 1) by positivity)
    nlinarith [Real.sqrt_nonneg (64 * (|T| + 1))]
  set θ : ℝ := Complex.arg Z
  set w₂ : ℂ := saddleW2 θ
  set z₀ : ℂ := (s : ℂ) * w₂
  set φ₀ : ℂ := pearceyPhase (T : ℂ) Z z₀
  let I_piece : ℕ → ℂ := fun m => triangleMid m T Z + triangleRight m T Z + triangleLeft m T Z
  let J : ℕ → ℂ := fun m => (s : ℂ) ^ (m + 1) * I_piece m
  have hJ_eq : ∀ m : ℕ,
      (-(∫ r in Ioi (0 : ℝ), rayDir₁ * ((r : ℂ) * rayDir₁ - z₀) ^ m *
          exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * rayDir₁))) +
       (∫ r in Ioi (0 : ℝ), rayDir₂ * ((r : ℂ) * rayDir₂ - z₀) ^ m *
          exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * rayDir₂)))) = exp φ₀ * J m := by
    intro m
    have h := pearceyMoment_centered_triangle m T hZne
    calc
      (-(∫ r in Ioi (0 : ℝ), rayDir₁ * ((r : ℂ) * rayDir₁ - z₀) ^ m *
            exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * rayDir₁))) +
        (∫ r in Ioi (0 : ℝ), rayDir₂ * ((r : ℂ) * rayDir₂ - z₀) ^ m *
            exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * rayDir₂))))
          = (s : ℂ) ^ (m + 1) * exp φ₀ * I_piece m := h
      _ = exp φ₀ * J m := by simp only [J]; ring
  have hI0_lb : c₀ * s ^ (-2 : ℤ) ≤ ‖I_piece 0‖ := hlb hZim hs_S0
  have hI0_ne : I_piece 0 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hI0_lb
    have : 0 < c₀ * s ^ (-2 : ℤ) := by positivity
    linarith
  have hJ0_ne : J 0 ≠ 0 := by
    simp only [J, zero_add, pow_one]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne') hI0_ne
  have hM_expr :
      pearceyTau (T : ℂ) Z = exp φ₀ * J 0 ∧
      deriv (pearceyTau (T : ℂ)) Z = (-I) * exp φ₀ * (J 1 + z₀ * J 0) ∧
      deriv (deriv (pearceyTau (T : ℂ))) Z = (-1 : ℂ) * exp φ₀ * (J 2 + 2 * z₀ * J 1 + z₀ ^ 2 * J 0) ∧
      deriv (deriv (deriv (pearceyTau (T : ℂ)))) Z =
        I * exp φ₀ * (J 3 + 3 * z₀ * J 2 + 3 * z₀ ^ 2 * J 1 + z₀ ^ 3 * J 0) := by
    have htau0 : pearceyTau (T : ℂ) Z = exp φ₀ * J 0 := by
      have h := hJ_eq 0
      simpa [pearceyTau, pearceyMoment, pearceyRayMoment, pearceyIntegrand] using h
    have hint_raw : ∀ {e : ℂ}, I * e ^ 4 = -1 → ‖e‖ = 1 → ∀ k : ℕ,
        IntegrableOn (fun r : ℝ => e * ((r : ℂ) * e) ^ k *
          exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * e))) (Ioi (0 : ℝ)) := by
      intro e he4 hen k
      have h := integrableOn_pearceyIntegrand k he4 hen 0 (T : ℂ) Z
      have hrew : (fun r : ℝ => e * ((r : ℂ) * e) ^ k * exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * e))) =
          fun r : ℝ => (I ^ k) * pearceyIntegrand k 0 e (T : ℂ) Z r := by
        ext r
        simp only [pearceyIntegrand, zero_add]
        have : I ^ k * (-I * ((r : ℂ) * e)) ^ k = ((r : ℂ) * e) ^ k := by
          rw [← mul_pow]
          have : I * (-I * ((r : ℂ) * e)) = (r : ℂ) * e := by
            calc
              I * (-I * ((r : ℂ) * e)) = -(I ^ 2) * ((r : ℂ) * e) := by ring
              _ = -(-1) * ((r : ℂ) * e) := by rw [I_sq]
              _ = (r : ℂ) * e := by ring
          rw [this]
        linear_combination e * exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * e)) * this.symm
      rw [hrew]
      exact h.const_mul (I ^ k)
    have hraw_eq : ∀ k : ℕ,
        (-(∫ r in Ioi (0 : ℝ), rayDir₁ * ((r : ℂ) * rayDir₁) ^ k *
            exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * rayDir₁))) +
         (∫ r in Ioi (0 : ℝ), rayDir₂ * ((r : ℂ) * rayDir₂) ^ k *
            exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * rayDir₂)))) =
          I ^ k * pearceyMoment k 0 (T : ℂ) Z := by
      intro k
      have h1 : ∀ {e : ℂ}, (∫ r in Ioi (0 : ℝ), e * ((r : ℂ) * e) ^ k *
          exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * e))) =
          I ^ k * pearceyRayMoment k 0 e (T : ℂ) Z := by
        intro e
        unfold pearceyRayMoment
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
        simp only [pearceyIntegrand, zero_add]
        have : I ^ k * (-I * ((r : ℂ) * e)) ^ k = ((r : ℂ) * e) ^ k := by
          rw [← mul_pow]
          calc
            (I * (-I * ((r : ℂ) * e))) ^ k = (-(I ^ 2) * ((r : ℂ) * e)) ^ k := by ring_nf
            _ = (-(-1) * ((r : ℂ) * e)) ^ k := by rw [I_sq]
            _ = ((r : ℂ) * e) ^ k := by ring_nf
        linear_combination e * exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * e)) * this.symm
      rw [h1, h1]
      unfold pearceyMoment
      ring
    have hI0 : (I : ℂ) ^ 0 = 1 := pow_zero I
    have hI1 : (I : ℂ) ^ 1 = I := pow_one I
    have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, I_sq]; ring
    have hbin1 : exp φ₀ * J 1 = I * pearceyMoment 1 0 (T : ℂ) Z - z₀ * pearceyMoment 0 0 (T : ℂ) Z := by
      rw [← hJ_eq 1]
      have hray : ∀ {e : ℂ}, I * e ^ 4 = -1 → ‖e‖ = 1 →
          (∫ r in Ioi (0 : ℝ), e * ((r : ℂ) * e - z₀) ^ 1 *
            exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * e))) =
          (∫ r in Ioi (0 : ℝ), e * ((r : ℂ) * e) ^ 1 *
            exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * e))) -
          z₀ * (∫ r in Ioi (0 : ℝ), e * ((r : ℂ) * e) ^ 0 *
            exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * e))) := by
        intro e he4 hen
        rw [← integral_const_mul, ← integral_sub (hint_raw he4 hen 1) ((hint_raw he4 hen 0).const_mul z₀)]
        refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
        ring
      rw [hray mul_rayDir₁_pow_four norm_rayDir₁, hray mul_rayDir₂_pow_four norm_rayDir₂]
      have hr1 := hraw_eq 1
      have hr0 := hraw_eq 0
      rw [hI1] at hr1
      rw [hI0, one_mul] at hr0
      linear_combination hr1 - z₀ * hr0
    have hbin2 : exp φ₀ * J 2 = -pearceyMoment 2 0 (T : ℂ) Z -
        2 * z₀ * I * pearceyMoment 1 0 (T : ℂ) Z + z₀ ^ 2 * pearceyMoment 0 0 (T : ℂ) Z := by
      rw [← hJ_eq 2]
      have hray : ∀ {e : ℂ}, I * e ^ 4 = -1 → ‖e‖ = 1 →
          (∫ r in Ioi (0 : ℝ), e * ((r : ℂ) * e - z₀) ^ 2 *
            exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * e))) =
          (∫ r in Ioi (0 : ℝ), e * ((r : ℂ) * e) ^ 2 *
            exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * e))) -
          2 * z₀ * (∫ r in Ioi (0 : ℝ), e * ((r : ℂ) * e) ^ 1 *
            exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * e))) +
          z₀ ^ 2 * (∫ r in Ioi (0 : ℝ), e * ((r : ℂ) * e) ^ 0 *
            exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * e))) := by
        intro e he4 hen
        have h21 : IntegrableOn (fun r : ℝ =>
            e * ((r : ℂ) * e) ^ 2 * exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * e)) -
            2 * z₀ * (e * ((r : ℂ) * e) ^ 1 * exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * e))))
            (Ioi (0 : ℝ)) :=
          (hint_raw he4 hen 2).sub ((hint_raw he4 hen 1).const_mul (2 * z₀))
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_sub (hint_raw he4 hen 2) ((hint_raw he4 hen 1).const_mul (2 * z₀)),
          ← integral_add h21 ((hint_raw he4 hen 0).const_mul (z₀ ^ 2))]
        refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
        ring
      rw [hray mul_rayDir₁_pow_four norm_rayDir₁, hray mul_rayDir₂_pow_four norm_rayDir₂]
      have hr2 := hraw_eq 2
      have hr1 := hraw_eq 1
      have hr0 := hraw_eq 0
      rw [I_sq] at hr2
      rw [hI1] at hr1
      rw [hI0, one_mul] at hr0
      linear_combination hr2 - 2 * z₀ * hr1 + z₀ ^ 2 * hr0
    have hbin3 : exp φ₀ * J 3 = -I * pearceyMoment 3 0 (T : ℂ) Z +
        3 * z₀ * pearceyMoment 2 0 (T : ℂ) Z +
        3 * z₀ ^ 2 * I * pearceyMoment 1 0 (T : ℂ) Z - z₀ ^ 3 * pearceyMoment 0 0 (T : ℂ) Z := by
      rw [← hJ_eq 3]
      have hray : ∀ {e : ℂ}, I * e ^ 4 = -1 → ‖e‖ = 1 →
          (∫ r in Ioi (0 : ℝ), e * ((r : ℂ) * e - z₀) ^ 3 *
            exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * e))) =
          (∫ r in Ioi (0 : ℝ), e * ((r : ℂ) * e) ^ 3 *
            exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * e))) -
          3 * z₀ * (∫ r in Ioi (0 : ℝ), e * ((r : ℂ) * e) ^ 2 *
            exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * e))) +
          3 * z₀ ^ 2 * (∫ r in Ioi (0 : ℝ), e * ((r : ℂ) * e) ^ 1 *
            exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * e))) -
          z₀ ^ 3 * (∫ r in Ioi (0 : ℝ), e * ((r : ℂ) * e) ^ 0 *
            exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * e))) := by
        intro e he4 hen
        have h32 : IntegrableOn (fun r : ℝ =>
            e * ((r : ℂ) * e) ^ 3 * exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * e)) -
            3 * z₀ * (e * ((r : ℂ) * e) ^ 2 * exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * e))))
            (Ioi (0 : ℝ)) :=
          (hint_raw he4 hen 3).sub ((hint_raw he4 hen 2).const_mul (3 * z₀))
        have h321 : IntegrableOn (fun r : ℝ =>
            (e * ((r : ℂ) * e) ^ 3 * exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * e)) -
            3 * z₀ * (e * ((r : ℂ) * e) ^ 2 * exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * e)))) +
            3 * z₀ ^ 2 * (e * ((r : ℂ) * e) ^ 1 * exp (pearceyPhase (T : ℂ) Z ((r : ℂ) * e))))
            (Ioi (0 : ℝ)) :=
          h32.add ((hint_raw he4 hen 1).const_mul (3 * z₀ ^ 2))
        rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
          ← integral_sub (hint_raw he4 hen 3) ((hint_raw he4 hen 2).const_mul (3 * z₀)),
          ← integral_add h32 ((hint_raw he4 hen 1).const_mul (3 * z₀ ^ 2)),
          ← integral_sub h321 ((hint_raw he4 hen 0).const_mul (z₀ ^ 3))]
        refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
        ring
      rw [hray mul_rayDir₁_pow_four norm_rayDir₁, hray mul_rayDir₂_pow_four norm_rayDir₂]
      have hr3 := hraw_eq 3
      have hr2 := hraw_eq 2
      have hr1 := hraw_eq 1
      have hr0 := hraw_eq 0
      rw [hI3] at hr3
      rw [I_sq] at hr2
      rw [hI1] at hr1
      rw [hI0, one_mul] at hr0
      linear_combination hr3 - 3 * z₀ * hr2 + 3 * z₀ ^ 2 * hr1 - z₀ ^ 3 * hr0
    rw [deriv_pearceyTau, deriv2_pearceyTau, deriv3_pearceyTau]
    have h0eq : pearceyMoment 0 0 (T : ℂ) Z = exp φ₀ * J 0 := htau0
    refine ⟨htau0, ?_, ?_, ?_⟩
    · have h1 := hbin1
      rw [h0eq] at h1
      linear_combination I * h1 + pearceyMoment 1 0 (T : ℂ) Z * I_sq
    · have h1 := hbin1
      have h2 := hbin2
      rw [h0eq] at h1 h2
      linear_combination h2 + 2 * z₀ * h1
    · have h1 := hbin1
      have h2 := hbin2
      have h3 := hbin3
      rw [h0eq] at h1 h2 h3
      linear_combination -I * h3 - 3 * z₀ * I * h2 - 3 * z₀ ^ 2 * I * h1 +
        pearceyMoment 3 0 (T : ℂ) Z * I_sq
  obtain ⟨htau_eq, htau1_eq, htau2_eq, htau3_eq⟩ := hM_expr
  have htau_ne : pearceyTau (T : ℂ) Z ≠ 0 := by
    rw [htau_eq]
    exact mul_ne_zero (Complex.exp_ne_zero _) hJ0_ne
  set q₁ : ℂ := J 1 / J 0
  set q₂ : ℂ := J 2 / J 0
  set q₃ : ℂ := J 3 / J 0
  have hI1_ub : ‖I_piece 1‖ ≤ (K₁ + 2 * K₁ * (1 * 8)) * s ^ (-4 : ℤ) := by
    obtain ⟨hm, hr, hl⟩ := hK₁ hZim hs2_64
    change ‖triangleMid 1 T Z‖ ≤ K₁ * s ^ (-2 * ((1 : ℕ) : ℤ) - 2) at hm
    rw [show (-2 * ((1 : ℕ) : ℤ) - 2 : ℤ) = -4 by rfl] at hm
    change ‖triangleRight 1 T Z‖ ≤ K₁ * Real.exp (-(s ^ 4 / 8)) at hr
    change ‖triangleLeft 1 T Z‖ ≤ K₁ * Real.exp (-(s ^ 4 / 8)) at hl
    have hexp := exp_neg_le_inv_pow 1 (show (0 : ℝ) < s ^ 4 / 8 by positivity)
    simp only [Nat.factorial_one, Nat.cast_one, pow_one] at hexp
    have hexp' : Real.exp (-(s ^ 4 / 8)) ≤ 8 * s ^ (-4 : ℤ) := by
      have hinv : 1 / (s ^ 4 / 8) = 8 * s ^ (-4 : ℤ) := by
        rw [show (-4 : ℤ) = -(4 : ℕ) by rfl, zpow_neg, zpow_natCast]
        field_simp [hs_pos.ne']
      linarith
    have hsum : ‖I_piece 1‖ ≤ K₁ * s ^ (-4 : ℤ) + 2 * K₁ * Real.exp (-(s ^ 4 / 8)) := by
      change ‖triangleMid 1 T Z + triangleRight 1 T Z + triangleLeft 1 T Z‖ ≤ _
      have h1 := norm_add_le (triangleMid 1 T Z + triangleRight 1 T Z) (triangleLeft 1 T Z)
      have h2 := norm_add_le (triangleMid 1 T Z) (triangleRight 1 T Z)
      linarith
    nlinarith
  have hI2_ub : ‖I_piece 2‖ ≤ (K₂ + 2 * K₂ * (2 * 8 ^ 2)) * s ^ (-6 : ℤ) := by
    obtain ⟨hm, hr, hl⟩ := hK₂ hZim hs2_64
    change ‖triangleMid 2 T Z‖ ≤ K₂ * s ^ (-2 * ((2 : ℕ) : ℤ) - 2) at hm
    rw [show (-2 * ((2 : ℕ) : ℤ) - 2 : ℤ) = -6 by rfl] at hm
    change ‖triangleRight 2 T Z‖ ≤ K₂ * Real.exp (-(s ^ 4 / 8)) at hr
    change ‖triangleLeft 2 T Z‖ ≤ K₂ * Real.exp (-(s ^ 4 / 8)) at hl
    have hexp := exp_neg_le_inv_pow 2 (show (0 : ℝ) < s ^ 4 / 8 by positivity)
    have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [hfac2] at hexp
    have hexp' : Real.exp (-(s ^ 4 / 8)) ≤ (2 * 8 ^ 2) * s ^ (-6 : ℤ) := by
      have h1 : 2 / (s ^ 4 / 8) ^ 2 = (2 * 8 ^ 2) * s ^ (-8 : ℤ) := by
        rw [show (-8 : ℤ) = -(8 : ℕ) by rfl, zpow_neg, zpow_natCast]
        field_simp [hs_pos.ne']
      have h2 : s ^ (-8 : ℤ) ≤ s ^ (-6 : ℤ) := zpow_le_zpow_right₀ hs1 (by omega)
      nlinarith
    have hsum : ‖I_piece 2‖ ≤ K₂ * s ^ (-6 : ℤ) + 2 * K₂ * Real.exp (-(s ^ 4 / 8)) := by
      change ‖triangleMid 2 T Z + triangleRight 2 T Z + triangleLeft 2 T Z‖ ≤ _
      have h1 := norm_add_le (triangleMid 2 T Z + triangleRight 2 T Z) (triangleLeft 2 T Z)
      have h2 := norm_add_le (triangleMid 2 T Z) (triangleRight 2 T Z)
      linarith
    nlinarith
  have hI3_ub : ‖I_piece 3‖ ≤ (K₃ + 2 * K₃ * (2 * 8 ^ 2)) * s ^ (-8 : ℤ) := by
    obtain ⟨hm, hr, hl⟩ := hK₃ hZim hs2_64
    change ‖triangleMid 3 T Z‖ ≤ K₃ * s ^ (-2 * ((3 : ℕ) : ℤ) - 2) at hm
    rw [show (-2 * ((3 : ℕ) : ℤ) - 2 : ℤ) = -8 by rfl] at hm
    change ‖triangleRight 3 T Z‖ ≤ K₃ * Real.exp (-(s ^ 4 / 8)) at hr
    change ‖triangleLeft 3 T Z‖ ≤ K₃ * Real.exp (-(s ^ 4 / 8)) at hl
    have hexp := exp_neg_le_inv_pow 2 (show (0 : ℝ) < s ^ 4 / 8 by positivity)
    have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [hfac2] at hexp
    have hexp' : Real.exp (-(s ^ 4 / 8)) ≤ (2 * 8 ^ 2) * s ^ (-8 : ℤ) := by
      have h1 : 2 / (s ^ 4 / 8) ^ 2 = (2 * 8 ^ 2) * s ^ (-8 : ℤ) := by
        rw [show (-8 : ℤ) = -(8 : ℕ) by rfl, zpow_neg, zpow_natCast]
        field_simp [hs_pos.ne']
      linarith
    have hsum : ‖I_piece 3‖ ≤ K₃ * s ^ (-8 : ℤ) + 2 * K₃ * Real.exp (-(s ^ 4 / 8)) := by
      change ‖triangleMid 3 T Z + triangleRight 3 T Z + triangleLeft 3 T Z‖ ≤ _
      have h1 := norm_add_le (triangleMid 3 T Z + triangleRight 3 T Z) (triangleLeft 3 T Z)
      have h2 := norm_add_le (triangleMid 3 T Z) (triangleRight 3 T Z)
      linarith
    nlinarith
  have hq1_ub : ‖q₁‖ ≤ M₁ * s ^ (-1 : ℤ) := by
    have hrew : q₁ = (s : ℂ) * (I_piece 1 / I_piece 0) := by
      simp only [q₁, J]
      have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      field_simp [hsne, hI0_ne]
      ring
    rw [hrew, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    have hdiv : ‖I_piece 1‖ / ‖I_piece 0‖ ≤ ((K₁ + 2 * K₁ * (1 * 8)) * s ^ (-4 : ℤ)) / (c₀ * s ^ (-2 : ℤ)) :=
      div_le_div₀ (by positivity) hI1_ub (by positivity) hI0_lb
    have hmul := mul_le_mul_of_nonneg_left hdiv hs_pos.le
    refine le_trans hmul ?_
    have hcalc : s * ((K₁ + 2 * K₁ * (1 * 8)) * s ^ (-4 : ℤ) / (c₀ * s ^ (-2 : ℤ))) =
        M₁ * s ^ (-1 : ℤ) := by
      simp only [M₁, zpow_neg]
      field_simp [hs_pos.ne', hc₀_pos.ne']
    linarith
  have hq2_ub : ‖q₂‖ ≤ M₂ * s ^ (-2 : ℤ) := by
    have hrew : q₂ = (s : ℂ) ^ 2 * (I_piece 2 / I_piece 0) := by
      simp only [q₂, J]
      have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      field_simp [hsne, hI0_ne]
      ring
    rw [hrew, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    have hdiv : ‖I_piece 2‖ / ‖I_piece 0‖ ≤ ((K₂ + 2 * K₂ * (2 * 8 ^ 2)) * s ^ (-6 : ℤ)) / (c₀ * s ^ (-2 : ℤ)) :=
      div_le_div₀ (by positivity) hI2_ub (by positivity) hI0_lb
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ s ^ 2)
    refine le_trans hmul ?_
    have hcalc : s ^ 2 * ((K₂ + 2 * K₂ * (2 * 8 ^ 2)) * s ^ (-6 : ℤ) / (c₀ * s ^ (-2 : ℤ))) =
        M₂ * s ^ (-2 : ℤ) := by
      simp only [M₂, zpow_neg]
      field_simp [hs_pos.ne', hc₀_pos.ne']
    linarith
  have hq3_ub : ‖q₃‖ ≤ M₃ * s ^ (-3 : ℤ) := by
    have hrew : q₃ = (s : ℂ) ^ 3 * (I_piece 3 / I_piece 0) := by
      simp only [q₃, J]
      have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      field_simp [hsne, hI0_ne]
      ring
    rw [hrew, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    have hdiv : ‖I_piece 3‖ / ‖I_piece 0‖ ≤ ((K₃ + 2 * K₃ * (2 * 8 ^ 2)) * s ^ (-8 : ℤ)) / (c₀ * s ^ (-2 : ℤ)) :=
      div_le_div₀ (by positivity) hI3_ub (by positivity) hI0_lb
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ s ^ 3)
    refine le_trans hmul ?_
    have hcalc : s ^ 3 * ((K₃ + 2 * K₃ * (2 * 8 ^ 2)) * s ^ (-8 : ℤ) / (c₀ * s ^ (-2 : ℤ))) =
        M₃ * s ^ (-3 : ℤ) := by
      simp only [M₃, zpow_neg]
      field_simp [hs_pos.ne', hc₀_pos.ne']
    linarith
  have hI2 : (I : ℂ) ^ 2 = -1 := I_sq
  have hI4_pow : (I : ℂ) ^ 4 = 1 := by
    calc
      (I : ℂ) ^ 4 = (I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [I_sq]
      _ = 1 := by ring
  have hL_eq : pearceyLambda (T : ℂ) Z = 2 * (z₀ + q₁) := by
    unfold pearceyLambda
    rw [htau1_eq, htau_eq]
    have hexp_ne : exp φ₀ ≠ 0 := Complex.exp_ne_zero _
    simp only [q₁]
    field_simp [hexp_ne, hJ0_ne]
    ring_nf
    simp only [hI2]
    ring
  have hLd_at : HasDerivAt (pearceyLambda (T : ℂ))
      (2 * I * (deriv (deriv (pearceyTau (T : ℂ))) Z / pearceyTau (T : ℂ) Z -
        (deriv (pearceyTau (T : ℂ)) Z / pearceyTau (T : ℂ) Z) ^ 2)) Z := by
    have ht0 : HasDerivAt (pearceyTau (T : ℂ)) (deriv (pearceyTau (T : ℂ)) Z) Z :=
      (differentiable_pearceyTau (T : ℂ) Z).hasDerivAt
    have ht1 : HasDerivAt (deriv (pearceyTau (T : ℂ))) (deriv (deriv (pearceyTau (T : ℂ))) Z) Z := by
      have : Differentiable ℂ (deriv (pearceyTau (T : ℂ))) := by
        have heq : deriv (pearceyTau (T : ℂ)) = fun z => pearceyMoment 1 0 (T : ℂ) z :=
          funext (deriv_pearceyTau (T : ℂ))
        rw [heq]
        exact differentiable_pearceyMoment_Z 1 0 (T : ℂ)
      exact (this Z).hasDerivAt
    have hdiv := (ht1.fun_div ht0 htau_ne).const_mul (2 * I)
    have hfun : pearceyLambda (T : ℂ) =
        fun z => 2 * I * (deriv (pearceyTau (T : ℂ)) z / pearceyTau (T : ℂ) z) := rfl
    rw [hfun]
    convert hdiv using 1
    field_simp [htau_ne]
  have hLd_eq : deriv (pearceyLambda (T : ℂ)) Z = -2 * I * (q₂ - q₁ ^ 2) := by
    rw [hLd_at.deriv, htau2_eq, htau1_eq, htau_eq]
    have hexp_ne : exp φ₀ ≠ 0 := Complex.exp_ne_zero _
    simp only [q₁, q₂]
    field_simp [hexp_ne, hJ0_ne]
    ring_nf
    simp only [hI2]
    ring
  have hLdd_at : HasDerivAt (deriv (pearceyLambda (T : ℂ)))
      (2 * I * (deriv (deriv (deriv (pearceyTau (T : ℂ)))) Z / pearceyTau (T : ℂ) Z -
        3 * (deriv (deriv (pearceyTau (T : ℂ))) Z / pearceyTau (T : ℂ) Z) *
          (deriv (pearceyTau (T : ℂ)) Z / pearceyTau (T : ℂ) Z) +
        2 * (deriv (pearceyTau (T : ℂ)) Z / pearceyTau (T : ℂ) Z) ^ 3)) Z := by
    have hopen : IsOpen {z : ℂ | pearceyTau (T : ℂ) z ≠ 0} :=
      isOpen_ne.preimage (differentiable_pearceyTau (T : ℂ)).continuous
    have hev : deriv (pearceyLambda (T : ℂ)) =ᶠ[𝓝 Z]
        fun z => 2 * I * (deriv (deriv (pearceyTau (T : ℂ))) z / pearceyTau (T : ℂ) z -
          (deriv (pearceyTau (T : ℂ)) z / pearceyTau (T : ℂ) z) ^ 2) := by
      filter_upwards [hopen.mem_nhds htau_ne] with z hz
      have ht0 : HasDerivAt (pearceyTau (T : ℂ)) (deriv (pearceyTau (T : ℂ)) z) z :=
        (differentiable_pearceyTau (T : ℂ) z).hasDerivAt
      have ht1 : HasDerivAt (deriv (pearceyTau (T : ℂ))) (deriv (deriv (pearceyTau (T : ℂ))) z) z := by
        have heq : deriv (pearceyTau (T : ℂ)) = fun w => pearceyMoment 1 0 (T : ℂ) w :=
          funext (deriv_pearceyTau (T : ℂ))
        rw [heq]
        exact (differentiable_pearceyMoment_Z 1 0 (T : ℂ) z).hasDerivAt
      have hdiv := (ht1.fun_div ht0 hz).const_mul (2 * I)
      have hderiv := hdiv.deriv
      unfold pearceyLambda
      rw [hderiv]
      field_simp [hz]
    have ht0 : HasDerivAt (pearceyTau (T : ℂ)) (deriv (pearceyTau (T : ℂ)) Z) Z :=
      (differentiable_pearceyTau (T : ℂ) Z).hasDerivAt
    have ht1 : HasDerivAt (deriv (pearceyTau (T : ℂ))) (deriv (deriv (pearceyTau (T : ℂ))) Z) Z := by
      have heq : deriv (pearceyTau (T : ℂ)) = fun w => pearceyMoment 1 0 (T : ℂ) w :=
        funext (deriv_pearceyTau (T : ℂ))
      rw [heq]
      exact (differentiable_pearceyMoment_Z 1 0 (T : ℂ) Z).hasDerivAt
    have ht2 : HasDerivAt (deriv (deriv (pearceyTau (T : ℂ))))
        (deriv (deriv (deriv (pearceyTau (T : ℂ)))) Z) Z := by
      have heq : deriv (deriv (pearceyTau (T : ℂ))) = fun w => pearceyMoment 2 0 (T : ℂ) w :=
        funext (deriv2_pearceyTau (T : ℂ))
      rw [heq]
      exact (differentiable_pearceyMoment_Z 2 0 (T : ℂ) Z).hasDerivAt
    have hd_a := ht1.fun_div ht0 htau_ne
    have hd_b := ht2.fun_div ht0 htau_ne
    have hd_a2 : HasDerivAt (fun z => (deriv (pearceyTau (T : ℂ)) z / pearceyTau (T : ℂ) z) ^ 2)
        (2 * (deriv (pearceyTau (T : ℂ)) Z / pearceyTau (T : ℂ) Z) *
          ((deriv (deriv (pearceyTau (T : ℂ))) Z * pearceyTau (T : ℂ) Z -
            deriv (pearceyTau (T : ℂ)) Z * deriv (pearceyTau (T : ℂ)) Z) / pearceyTau (T : ℂ) Z ^ 2)) Z := by
      convert hd_a.fun_mul hd_a using 1
      · ext z; ring
      · ring
    have hd_rhs := (hd_b.fun_sub hd_a2).const_mul (2 * I)
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    convert hd_rhs using 1
    field_simp [htau_ne]
    ring
  have hLdd_eq : deriv (deriv (pearceyLambda (T : ℂ))) Z =
      -2 * (q₃ - 3 * q₂ * q₁ + 2 * q₁ ^ 3) := by
    rw [hLdd_at.deriv, htau3_eq, htau2_eq, htau1_eq, htau_eq]
    have hexp_ne : exp φ₀ ≠ 0 := Complex.exp_ne_zero _
    simp only [q₁, q₂, q₃]
    field_simp [hexp_ne, hJ0_ne]
    ring_nf
    simp only [hI2, hI4_pow]
    ring
  obtain ⟨hw2_n, _, _, _, _, _, _, _⟩ := saddle_geom θ
  refine ⟨htau_ne, ?_, ?_, ?_⟩
  · rw [hL_eq, norm_mul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    have hz0n : ‖z₀‖ = s := by
      simp [z₀, w₂, hw2_n, Real.norm_of_nonneg hs_pos.le]
    have hq1_le : ‖q₁‖ ≤ M₁ * s := by
      have : s ^ (-1 : ℤ) ≤ s := by
        rw [zpow_neg_one]
        have : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
        linarith
      exact le_trans hq1_ub (mul_le_mul_of_nonneg_left this (by positivity))
    have hs_le_R : s ≤ R ^ (1 / 3 : ℝ) := by
      have : R / 4 ≤ R := by linarith
      exact Real.rpow_le_rpow (by positivity) this (by norm_num)
    calc
      2 * ‖z₀ + q₁‖ ≤ 2 * (‖z₀‖ + ‖q₁‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ ≤ 2 * (1 + M₁) * s := by rw [hz0n]; linarith
      _ ≤ C * R ^ (1 / 3 : ℝ) :=
        mul_le_mul (le_max_left _ _) hs_le_R hs_pos.le hCnn
  · rw [hLd_eq, norm_mul, norm_mul, norm_neg, norm_I, mul_one]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    have hq1sq : ‖q₁ ^ 2‖ ≤ M₁ ^ 2 * s ^ (-2 : ℤ) := by
      rw [norm_pow]
      have h1 := pow_le_pow_left₀ (norm_nonneg q₁) hq1_ub 2
      have h2' : (M₁ * s ^ (-1 : ℤ)) ^ 2 = M₁ ^ 2 * s ^ (-2 : ℤ) := by
        rw [mul_pow, ← zpow_natCast (s ^ (-1 : ℤ)) 2, ← zpow_mul]
        norm_num
      linarith
    have hs_rpow : s ^ (-2 : ℤ) = (4 : ℝ) ^ (2 / 3 : ℝ) * R ^ (-(2 / 3 : ℝ)) := by
      have h1 : s ^ (-2 : ℤ) = s ^ (-2 : ℝ) := by norm_cast
      rw [h1]
      simp only [s, saddleScale, R]
      rw [← Real.rpow_mul (by positivity), Real.div_rpow hRpos.le (by norm_num),
        div_eq_mul_inv, ← Real.rpow_neg (by norm_num), mul_comm]
      norm_num
      rfl
    calc
      2 * ‖q₂ - q₁ ^ 2‖ ≤ 2 * (‖q₂‖ + ‖q₁ ^ 2‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      _ ≤ 2 * (M₂ + M₁ ^ 2) * s ^ (-2 : ℤ) := by linarith
      _ = 2 * (M₂ + M₁ ^ 2) * (4 : ℝ) ^ (2 / 3 : ℝ) * R ^ (-(2 / 3 : ℝ)) := by
        rw [hs_rpow]; ring
      _ ≤ C * R ^ (-(2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (by positivity)
  · rw [hLdd_eq, norm_mul, norm_neg]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    have hq21 : ‖3 * q₂ * q₁‖ ≤ 3 * M₂ * M₁ * s ^ (-3 : ℤ) := by
      rw [norm_mul, norm_mul]
      have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
      rw [h3]
      have hm := mul_le_mul hq2_ub hq1_ub (norm_nonneg q₁) (by positivity)
      have hz : s ^ (-2 : ℤ) * s ^ (-1 : ℤ) = s ^ (-3 : ℤ) := by
        rw [← zpow_add₀ hs_pos.ne']; norm_num
      have hm' : ‖q₂‖ * ‖q₁‖ ≤ M₂ * M₁ * s ^ (-3 : ℤ) := by
        calc
          ‖q₂‖ * ‖q₁‖ ≤ M₂ * s ^ (-2 : ℤ) * (M₁ * s ^ (-1 : ℤ)) := hm
          _ = M₂ * M₁ * (s ^ (-2 : ℤ) * s ^ (-1 : ℤ)) := by ring
          _ = M₂ * M₁ * s ^ (-3 : ℤ) := by rw [hz]
      linarith
    have hq13 : ‖2 * q₁ ^ 3‖ ≤ 2 * M₁ ^ 3 * s ^ (-3 : ℤ) := by
      rw [norm_mul, norm_pow]
      have h2' : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2']
      have hp := pow_le_pow_left₀ (norm_nonneg q₁) hq1_ub 3
      have hz : (M₁ * s ^ (-1 : ℤ)) ^ 3 = M₁ ^ 3 * s ^ (-3 : ℤ) := by
        rw [mul_pow, ← zpow_natCast (s ^ (-1 : ℤ)) 3, ← zpow_mul]; norm_num
      nlinarith
    have hs_rpow : s ^ (-3 : ℤ) = 4 * R ^ (-1 : ℝ) := by
      rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast, Real.rpow_neg_one]
      have : s ^ 3 = R / 4 := by linarith
      rw [this]
      field_simp [hRpos.ne']
    calc
      2 * ‖q₃ - 3 * q₂ * q₁ + 2 * q₁ ^ 3‖
        ≤ 2 * (‖q₃‖ + ‖3 * q₂ * q₁‖ + ‖2 * q₁ ^ 3‖) := by
          have h1 := norm_add_le (q₃ - 3 * q₂ * q₁) (2 * q₁ ^ 3)
          have h2' := norm_sub_le q₃ (3 * q₂ * q₁)
          linarith
      _ ≤ 2 * (M₃ + 3 * M₂ * M₁ + 2 * M₁ ^ 3) * s ^ (-3 : ℤ) := by linarith
      _ = 2 * (M₃ + 3 * M₂ * M₁ + 2 * M₁ ^ 3) * 4 * R ^ (-1 : ℝ) := by
        rw [hs_rpow]; ring
      _ ≤ C * R ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (by positivity)

theorem pearceyTau_exists_ne_zero (T : ℝ) : ∃ Z : ℂ, pearceyTau (T : ℂ) Z ≠ 0 := by
  obtain ⟨R₀, _, hR₀1, _, hbound⟩ := pearceyLambda_bounds_upperHalfPlane T
  refine ⟨(R₀ : ℂ), (hbound (R₀ : ℂ) (by simp) (by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)])).1⟩

end PearceyString
