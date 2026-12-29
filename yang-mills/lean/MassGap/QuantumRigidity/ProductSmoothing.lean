module

public import MassGap.QuantumRigidity.ProductTranslation
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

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
variable {N n : ℕ}

private theorem cont_integrable {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [MeasurableSpace A] [OpensMeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {f : A → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def cfgKernel (δ : ℝ) (a : RestCfg N n) : ℝ :=
  ∏ e, graphKernel δ (a e)

theorem cfgKernel_nonneg (δ : ℝ) (hδ : 0 < δ) (a : RestCfg N n) :
    0 ≤ cfgKernel δ a :=
  Finset.prod_nonneg fun e _ => graphKernel_nonneg δ hδ (a e)

theorem cfgKernel_continuous (δ : ℝ) : Continuous (cfgKernel (N := N) (n := n) δ) :=
  continuous_finsetProd _ fun e _ => (graphKernel_continuous δ).comp (continuous_apply e)

theorem cfgKernel_integral {δ : ℝ} (hδ : 0 < δ) :
    ∫ a : RestCfg N n, cfgKernel δ a ∂restHaar N n = 1 := by
  unfold cfgKernel restHaar
  rw [integral_fintype_prod_eq_prod]
  simp_rw [graphKernel_integral hδ]
  simp

theorem cfgKernel_zero {δ : ℝ} (hδ : 0 < δ) (a : RestCfg N n) (e : Fin n)
    (he : δ ≤ ‖(a e).val-1‖) : cfgKernel δ a = 0 := by
  unfold cfgKernel
  exact Finset.prod_eq_zero (Finset.mem_univ e) (graphKernel_zero hδ (a e) he)

def cfgSmooth (δ : ℝ) (f : RestCfg N n → ℝ) (u : RestCfg N n) : ℝ :=
  ∫ a : RestCfg N n, cfgKernel δ a * f (a*u) ∂restHaar N n

theorem cfgSmooth_continuous (δ : ℝ) (f : RestCfg N n → ℝ) (hf : Continuous f) :
    Continuous (cfgSmooth δ f) := by
  have hc : Continuous (Function.uncurry (fun u a : RestCfg N n => cfgKernel δ a*f (a*u))) := by
    change Continuous (fun z : RestCfg N n × RestCfg N n => cfgKernel δ z.2*f (z.2*z.1))
    exact ((cfgKernel_continuous δ).comp continuous_snd).mul (hf.comp (continuous_snd.mul continuous_fst))
  change Continuous (fun u : RestCfg N n => ∫ a : RestCfg N n, cfgKernel δ a * f (a*u) ∂restHaar N n)
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := restHaar N n) hc
      (s := Set.univ) isCompact_univ)

theorem cfgSmooth_kernel_form (δ : ℝ) (f : RestCfg N n → ℝ) (u : RestCfg N n) :
    cfgSmooth δ f u = ∫ v : RestCfg N n, cfgKernel δ (v*u⁻¹)*f v ∂restHaar N n := by
  unfold cfgSmooth
  rw [← integral_mul_right_eq_self (μ := restHaar N n) (fun v => cfgKernel δ (v*u⁻¹)*f v) u]
  simp [mul_assoc]

theorem cfgSmooth_sq_error {δ : ℝ} (hδ : 0 < δ) (f : RestCfg N n → ℝ) (hf : Continuous f) :
    (∫ u : RestCfg N n, (cfgSmooth δ f u-f u)^2 ∂restHaar N n) ≤
      ∫ a : RestCfg N n, cfgKernel δ a * (cfgTranslate f a)^2 ∂restHaar N n := by
  have hp (u : RestCfg N n) :
      (cfgSmooth δ f u-f u)^2 ≤
        ∫ a : RestCfg N n, cfgKernel δ a * (f (a*u)-f u)^2 ∂restHaar N n := by
    have hc : Continuous (fun a : RestCfg N n => f (a*u)-f u) :=
      (hf.comp (continuous_id.mul continuous_const)).sub continuous_const
    have h := weighted_square (restHaar N n) (cfgKernel δ) (fun a => f (a*u)-f u)
      (cfgKernel_continuous δ) hc (cfgKernel_nonneg δ hδ) (cfgKernel_integral hδ)
    have heq : (fun a : RestCfg N n => cfgKernel δ a * (f (a*u)-f u)) =
        fun a => cfgKernel δ a * f (a*u)-f u*cfgKernel δ a := by funext a; ring
    rw [heq, integral_sub (f := fun a : RestCfg N n => cfgKernel δ a*f (a*u)) (g := fun a : RestCfg N n => f u*cfgKernel δ a)
      (cont_integrable ((cfgKernel_continuous δ).mul (hf.comp (continuous_id.mul continuous_const))))
      (cont_integrable (continuous_const.mul (cfgKernel_continuous δ))),
      integral_const_mul, cfgKernel_integral hδ, mul_one] at h
    exact h
  have hc : Continuous (Function.uncurry (fun u a : RestCfg N n =>
      cfgKernel δ a*(f (a*u)-f u)^2)) := by
    change Continuous (fun z : RestCfg N n × RestCfg N n => cfgKernel δ z.2*(f (z.2*z.1)-f z.1)^2)
    exact ((cfgKernel_continuous δ).comp continuous_snd).mul
      (((hf.comp (continuous_snd.mul continuous_fst)).sub (hf.comp continuous_fst)).pow 2)
  have hci : Continuous (fun u : RestCfg N n =>
      ∫ a : RestCfg N n, cfgKernel δ a * (f (a*u)-f u)^2 ∂restHaar N n) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := restHaar N n) hc
        (s := Set.univ) isCompact_univ)
  have h := integral_mono (μ := restHaar N n) (cont_integrable (((cfgSmooth_continuous δ f hf).sub hf).pow 2))
    (cont_integrable hci) hp
  rw [integral_integral_swap (μ := restHaar N n) (ν := restHaar N n) (cont_integrable hc)] at h
  simp_rw [integral_const_mul] at h
  have heq (a : RestCfg N n) : (cfgTranslate f a)^2 =
      ∫ u : RestCfg N n, (f (a*u)-f u)^2 ∂restHaar N n :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  simp_rw [heq]
  exact h

theorem cfgSmooth_uniform (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (f : RestState N (n+1)),
      (∫ u : RestCfg N (n+1), (cfgSmooth δ f.wave u-f.wave u)^2 ∂restHaar N (n+1)) ≤
        ε^2 * cfgAxisEnergy f.grad := by
  obtain ⟨δ,hδ,hloc⟩ := cfgTranslate_local (N := N) (n := n) hN hε
  refine ⟨δ,hδ,?_⟩
  intro f
  refine (cfgSmooth_sq_error hδ f.wave f.cont).trans ?_
  have hpt (a : RestCfg N (n+1)) :
      cfgKernel δ a * (cfgTranslate f.wave a)^2 ≤
        cfgKernel δ a * (ε^2 * cfgAxisEnergy f.grad) := by
    by_cases ha : ∀ e, ‖(a e).val-1‖ < δ
    · have h := hloc f a ha
      have h0 : 0 ≤ cfgTranslate f.wave a := Real.sqrt_nonneg _
      have hh := (sq_le_sq₀ h0 (by positivity : 0 ≤ ε * Real.sqrt (cfgAxisEnergy f.grad))).mpr h
      rw [mul_pow,Real.sq_sqrt (cfgAxisEnergy_nonneg f.grad)] at hh
      exact mul_le_mul_of_nonneg_left hh (cfgKernel_nonneg δ hδ a)
    · push Not at ha
      obtain ⟨e,he⟩ := ha
      rw [cfgKernel_zero hδ a e he,zero_mul,zero_mul]
  have h := integral_mono (μ := restHaar N (n+1))
    (cont_integrable ((cfgKernel_continuous δ).mul ((cfgTranslate_continuous f.wave f.cont).pow 2)))
    (cont_integrable ((cfgKernel_continuous δ).mul continuous_const)) hpt
  change (∫ a : RestCfg N (n+1), cfgKernel δ a * (cfgTranslate f.wave a)^2 ∂restHaar N (n+1)) ≤
    ∫ a : RestCfg N (n+1), cfgKernel δ a * (ε^2 * cfgAxisEnergy f.grad) ∂restHaar N (n+1) at h
  rw [integral_mul_const,cfgKernel_integral hδ,one_mul] at h
  exact h

end SUNRigidity
end YMMassGap
