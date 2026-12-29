module

public import MassGap.QuantumRigidity.PathBounds

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open scoped BigOperators Matrix Matrix.Norms.Frobenius
open MeasureTheory Set Real Topology Filter
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
namespace YMMassGap
namespace SUNRigidity
variable {N : ℕ}

private theorem cont_integrable {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [OpensMeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {f : A → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def graphBump (δ : ℝ) (u : SUN N) : ℝ :=
  (max 0 (δ^2-‖u.val-1‖^2))^2

theorem graphBump_continuous (δ : ℝ) : Continuous (graphBump (N := N) δ) := by
  unfold graphBump
  fun_prop

theorem graphBump_nonneg (δ : ℝ) (u : SUN N) : 0 ≤ graphBump δ u := sq_nonneg _

theorem graphBump_zero (δ : ℝ) (hδ : 0 ≤ δ) (u : SUN N)
    (hu : δ ≤ ‖u.val-1‖) : graphBump δ u = 0 := by
  unfold graphBump
  rw [max_eq_left (by nlinarith [norm_nonneg (u.val-(1:Mat N))]),zero_pow (by decide : (2:ℕ) ≠ 0)]

def graphBumpMass (N : ℕ) (δ : ℝ) : ℝ :=
  ∫ u : SUN N, graphBump δ u ∂sunHaar N

theorem graphBumpMass_pos {δ : ℝ} (hδ : 0 < δ) : 0 < graphBumpMass N δ := by
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (graphBump_continuous δ) (HasCompactSupport.of_compactSpace _) (graphBump_nonneg δ)
    (x := (1:SUN N))
  simp [graphBump, hδ.ne']

def graphKernel (δ : ℝ) (u : SUN N) : ℝ :=
  graphBump δ u / graphBumpMass N δ

theorem graphKernel_nonneg (δ : ℝ) (hδ : 0 < δ) (u : SUN N) :
    0 ≤ graphKernel δ u :=
  div_nonneg (graphBump_nonneg δ u) (graphBumpMass_pos (N := N) hδ).le

theorem graphKernel_continuous (δ : ℝ) : Continuous (graphKernel (N := N) δ) :=
  (graphBump_continuous δ).div_const _

theorem graphKernel_integral {δ : ℝ} (hδ : 0 < δ) :
    ∫ u : SUN N, graphKernel δ u ∂sunHaar N = 1 := by
  unfold graphKernel
  rw [integral_div]
  exact div_self (graphBumpMass_pos (N := N) hδ).ne'

theorem graphKernel_zero {δ : ℝ} (hδ : 0 < δ) (u : SUN N) (hu : δ ≤ ‖u.val-1‖) :
    graphKernel δ u = 0 := by
  unfold graphKernel
  rw [graphBump_zero δ hδ.le u hu,zero_div]

theorem weighted_square {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [OpensMeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (k f : A → ℝ) (hk : Continuous k) (hf : Continuous f)
    (hk0 : ∀ a, 0 ≤ k a) (hk1 : ∫ a, k a ∂μ = 1) :
    (∫ a, k a * f a ∂μ)^2 ≤ ∫ a, k a * (f a)^2 ∂μ := by
  let c := ∫ a, k a * f a ∂μ
  have hn : 0 ≤ ∫ a, k a * (f a-c)^2 ∂μ :=
    integral_nonneg fun a => mul_nonneg (hk0 a) (sq_nonneg _)
  have heq : (fun a => k a * (f a-c)^2) =
      fun a => (k a * (f a)^2 - (2*c)*(k a*f a)) + c^2*k a := by
    funext a; ring
  rw [heq, integral_add (f := fun a => k a * (f a)^2 - (2*c)*(k a*f a)) (g := fun a => c^2*k a) (cont_integrable ((hk.mul (hf.pow 2)).sub
    (continuous_const.mul (hk.mul hf)))) (cont_integrable (continuous_const.mul hk)),
    integral_sub (f := fun a => k a * (f a)^2) (g := fun a => (2*c)*(k a*f a)) (cont_integrable (hk.mul (hf.pow 2)))
      (cont_integrable (continuous_const.mul (hk.mul hf))),
    integral_const_mul, integral_const_mul, hk1] at hn
  change c^2 ≤ _
  dsimp only [c] at *
  nlinarith

def graphSmooth (δ : ℝ) (f : SUN N → ℝ) (u : SUN N) : ℝ :=
  ∫ a : SUN N, graphKernel δ a * f (a*u) ∂sunHaar N

theorem graphSmooth_continuous (δ : ℝ) (f : SUN N → ℝ) (hf : Continuous f) :
    Continuous (graphSmooth δ f) := by
  have hc : Continuous (Function.uncurry (fun u a : SUN N => graphKernel δ a*f (a*u))) := by
    change Continuous (fun z : SUN N × SUN N => graphKernel δ z.2*f (z.2*z.1))
    exact ((graphKernel_continuous δ).comp continuous_snd).mul (hf.comp (continuous_snd.mul continuous_fst))
  change Continuous (fun u : SUN N => ∫ a : SUN N, graphKernel δ a * f (a*u) ∂sunHaar N)
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := sunHaar N) hc
      (s := Set.univ) isCompact_univ)

theorem graphSmooth_kernel_form (δ : ℝ) (f : SUN N → ℝ) (u : SUN N) :
    graphSmooth δ f u = ∫ v : SUN N, graphKernel δ (v*u⁻¹)*f v ∂sunHaar N := by
  unfold graphSmooth
  rw [← integral_mul_right_eq_self (μ := sunHaar N) (fun v => graphKernel δ (v*u⁻¹)*f v) u]
  simp [mul_assoc]

theorem graphSmooth_sq_error {δ : ℝ} (hδ : 0 < δ) (f : SUN N → ℝ) (hf : Continuous f) :
    (∫ u : SUN N, (graphSmooth δ f u-f u)^2 ∂sunHaar N) ≤
      ∫ a : SUN N, graphKernel δ a * (translateNorm f a)^2 ∂sunHaar N := by
  have hp (u : SUN N) :
      (graphSmooth δ f u-f u)^2 ≤
        ∫ a : SUN N, graphKernel δ a * (f (a*u)-f u)^2 ∂sunHaar N := by
    have hc : Continuous (fun a : SUN N => f (a*u)-f u) :=
      (hf.comp (continuous_id.mul continuous_const)).sub continuous_const
    have h := weighted_square (sunHaar N) (graphKernel δ) (fun a => f (a*u)-f u)
      (graphKernel_continuous δ) hc (graphKernel_nonneg δ hδ) (graphKernel_integral hδ)
    have heq : (fun a : SUN N => graphKernel δ a * (f (a*u)-f u)) =
        fun a => graphKernel δ a * f (a*u)-f u*graphKernel δ a := by funext a; ring
    rw [heq, integral_sub (f := fun a : SUN N => graphKernel δ a*f (a*u)) (g := fun a : SUN N => f u*graphKernel δ a)
      (cont_integrable ((graphKernel_continuous δ).mul (hf.comp (continuous_id.mul continuous_const))))
      (cont_integrable (continuous_const.mul (graphKernel_continuous δ))),
      integral_const_mul, graphKernel_integral hδ, mul_one] at h
    exact h
  have hc : Continuous (Function.uncurry (fun u a : SUN N =>
      graphKernel δ a*(f (a*u)-f u)^2)) := by
    change Continuous (fun z : SUN N × SUN N => graphKernel δ z.2*(f (z.2*z.1)-f z.1)^2)
    exact ((graphKernel_continuous δ).comp continuous_snd).mul
      (((hf.comp (continuous_snd.mul continuous_fst)).sub (hf.comp continuous_fst)).pow 2)
  have hci : Continuous (fun u : SUN N =>
      ∫ a : SUN N, graphKernel δ a * (f (a*u)-f u)^2 ∂sunHaar N) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := sunHaar N) hc
        (s := Set.univ) isCompact_univ)
  have h := integral_mono (μ := sunHaar N) (cont_integrable (((graphSmooth_continuous δ f hf).sub hf).pow 2))
    (cont_integrable hci) hp
  rw [integral_integral_swap (μ := sunHaar N) (ν := sunHaar N) (cont_integrable hc)] at h
  simp_rw [integral_const_mul] at h
  have heq (a : SUN N) : (translateNorm f a)^2 =
      ∫ u : SUN N, (f (a*u)-f u)^2 ∂sunHaar N :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  simp_rw [heq]
  exact h

theorem graphSmooth_uniform (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (f : SUN N → ℝ) (g : Axis N → SUN N → ℝ)
      (_hf : Continuous f) (_hg : ∀ i, Continuous (g i))
      (_hd : ∀ i u, HasDerivAt (fun t : ℝ => f (axisPath N i t*u)) (g i u) 0),
      (∫ u : SUN N, (graphSmooth δ f u-f u)^2 ∂sunHaar N) ≤ ε^2 * axisEnergy g := by
  obtain ⟨δ,hδ,hloc⟩ := translateNorm_local hN hε
  refine ⟨δ,hδ,?_⟩
  intro f g hf hg hd
  refine (graphSmooth_sq_error hδ f hf).trans ?_
  have hpt (a : SUN N) :
      graphKernel δ a * (translateNorm f a)^2 ≤
        graphKernel δ a * (ε^2 * axisEnergy g) := by
    by_cases ha : ‖a.val-1‖ < δ
    · have h := hloc f g hf hg hd a ha
      have h0 : 0 ≤ translateNorm f a := Real.sqrt_nonneg _
      have hh := (sq_le_sq₀ h0 (by positivity : 0 ≤ ε * Real.sqrt (axisEnergy g))).mpr h
      rw [mul_pow,Real.sq_sqrt (axisEnergy_nonneg g)] at hh
      exact mul_le_mul_of_nonneg_left hh (graphKernel_nonneg δ hδ a)
    · rw [graphKernel_zero hδ a (le_of_not_gt ha),zero_mul,zero_mul]
  have h := integral_mono (μ := sunHaar N)
    (cont_integrable ((graphKernel_continuous δ).mul ((translateNorm_continuous f hf).pow 2)))
    (cont_integrable ((graphKernel_continuous δ).mul continuous_const)) hpt
  change (∫ a : SUN N, graphKernel δ a * (translateNorm f a)^2 ∂sunHaar N) ≤ ∫ a : SUN N, graphKernel δ a * (ε^2 * axisEnergy g) ∂sunHaar N at h
  rw [integral_mul_const,graphKernel_integral hδ,one_mul] at h
  exact h

end SUNRigidity
end YMMassGap
