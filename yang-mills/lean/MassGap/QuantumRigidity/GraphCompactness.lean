module

public import MassGap.QuantumRigidity.ProductSmoothing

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

private theorem abs_integral_le_one (f : RestCfg N n → ℝ) (hf : Continuous f)
    (h : ∫ u, (f u)^2 ∂restHaar N n ≤ 1) :
    ∫ u, |f u| ∂restHaar N n ≤ 1 := by
  have hh := weighted_square (restHaar N n) (fun _ => 1) (fun a => |f a|)
    continuous_const hf.abs (fun _ => zero_le_one) (by simp)
  simp only [one_mul,sq_abs] at hh
  have h0 : 0 ≤ ∫ u, |f u| ∂restHaar N n := integral_nonneg fun _ => abs_nonneg _
  nlinarith

theorem cfgSmooth_bound (δ : ℝ) :
    ∃ C ≥ 0, ∀ (f : RestCfg N n → ℝ) (_hf : Continuous f)
      (_h : ∫ u, (f u)^2 ∂restHaar N n ≤ 1) (x : RestCfg N n), |cfgSmooth δ f x| ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (cfgKernel_continuous (N := N) (n := n) δ).continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro f hf h x
  rw [cfgSmooth_kernel_form,← Real.norm_eq_abs]
  calc
    _ ≤ ∫ v : RestCfg N n, ‖cfgKernel δ (v*x⁻¹)*f v‖ ∂restHaar N n := norm_integral_le_integral_norm _
    _ ≤ ∫ v : RestCfg N n, max C 0 * |f v| ∂restHaar N n := by
      apply integral_mono
      · exact cont_integrable (((cfgKernel_continuous δ).comp (continuous_id.mul continuous_const)).mul hf).norm
      · exact cont_integrable (continuous_const.mul hf.abs)
      · intro v
        change ‖cfgKernel δ (v*x⁻¹)*f v‖ ≤ max C 0 * |f v|
        rw [norm_mul,Real.norm_eq_abs (f v)]
        exact mul_le_mul_of_nonneg_right ((hC _ (mem_univ _)).trans (le_max_left _ _)) (abs_nonneg _)
    _ = max C 0 * (∫ v : RestCfg N n, |f v| ∂restHaar N n) := integral_const_mul _ _
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (abs_integral_le_one f hf h) (le_max_right C 0)]

theorem cfgSmooth_equi (δ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ (f : RestCfg N n → ℝ) (_hf : Continuous f)
      (_h : ∫ u, (f u)^2 ∂restHaar N n ≤ 1) (x y : RestCfg N n), dist x y < r →
      dist (cfgSmooth δ f x) (cfgSmooth δ f y) < ε := by
  have hc : Continuous (fun z : RestCfg N n × RestCfg N n => cfgKernel δ (z.1*z.2⁻¹)) :=
    (cfgKernel_continuous δ).comp (continuous_fst.mul continuous_snd.inv)
  obtain ⟨r,hr,hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) (ε/2) (by positivity)
  refine ⟨r,hr,?_⟩
  intro f hf h x y hxy
  rw [dist_eq_norm,cfgSmooth_kernel_form,cfgSmooth_kernel_form,
    ← integral_sub (f := fun v : RestCfg N n => cfgKernel δ (v*x⁻¹)*f v) (g := fun v : RestCfg N n => cfgKernel δ (v*y⁻¹)*f v) (cont_integrable (((cfgKernel_continuous δ).comp (continuous_id.mul continuous_const)).mul hf))
      (cont_integrable (((cfgKernel_continuous δ).comp (continuous_id.mul continuous_const)).mul hf))]
  have heq : (fun v : RestCfg N n => cfgKernel δ (v*x⁻¹)*f v-cfgKernel δ (v*y⁻¹)*f v) =
      fun v => (cfgKernel δ (v*x⁻¹)-cfgKernel δ (v*y⁻¹))*f v := by funext v; ring
  rw [heq]
  calc
    _ ≤ ∫ v : RestCfg N n, ‖(cfgKernel δ (v*x⁻¹)-cfgKernel δ (v*y⁻¹))*f v‖ ∂restHaar N n :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ v : RestCfg N n, (ε/2) * |f v| ∂restHaar N n := by
      apply integral_mono
      · exact cont_integrable
          ((((cfgKernel_continuous δ).comp (continuous_id.mul continuous_const)).sub
            ((cfgKernel_continuous δ).comp (continuous_id.mul continuous_const))).mul hf).norm
      · exact cont_integrable (continuous_const.mul hf.abs)
      · intro v
        have hh := hmod (a := (v,x)) (b := (v,y)) (by simpa only [dist_prod_same_left] using hxy)
        change dist (cfgKernel δ (v*x⁻¹)) (cfgKernel δ (v*y⁻¹)) < ε/2 at hh
        rw [dist_eq_norm] at hh
        change ‖(cfgKernel δ (v*x⁻¹)-cfgKernel δ (v*y⁻¹))*f v‖ ≤ (ε/2)*|f v|
        rw [norm_mul,Real.norm_eq_abs (f v)]
        exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg _)
    _ = (ε/2) * (∫ v : RestCfg N n, |f v| ∂restHaar N n) := integral_const_mul _ _
    _ < ε := by nlinarith [mul_le_mul_of_nonneg_left (abs_integral_le_one f hf h) (by positivity : 0 ≤ ε/2)]

def cfgSmoothMap (δ : ℝ) (f : C(RestCfg N n, ℝ)) : BoundedContinuousFunction (RestCfg N n) ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨cfgSmooth δ f, cfgSmooth_continuous δ f f.continuous⟩

def cfgSmoothFamily (N n : ℕ) (δ : ℝ) : Set (BoundedContinuousFunction (RestCfg N n) ℝ) :=
  {g | ∃ f : C(RestCfg N n, ℝ), (∫ x, (f x)^2 ∂restHaar N n) ≤ 1 ∧ cfgSmoothMap δ f = g}

theorem cfgSmoothFamily_compact (δ : ℝ) :
    IsCompact (closure (cfgSmoothFamily N n δ)) := by
  obtain ⟨C,hC,hbound⟩ := cfgSmooth_bound (N := N) (n := n) δ
  apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0:ℝ) C)
    (isCompact_closedBall _ _)
  · intro g x hg
    obtain ⟨f,hf,rfl⟩ := hg
    simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,cfgSmoothMap,
      BoundedContinuousFunction.mkOfCompact_apply,ContinuousMap.coe_mk] using
      hbound f f.continuous hf x
  · intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨r,hr,hmod⟩ := cfgSmooth_equi (N := N) (n := n) δ hε
    refine ⟨r,hr,?_⟩
    intro y hy i
    obtain ⟨f,hf,hEq⟩ := i.property
    rw [← hEq]
    exact hmod f f.continuous hf x y (by simpa [dist_comm] using hy)

def cfgLp (f : C(RestCfg N n,ℝ)) : Lp ℝ 2 (restHaar N n) :=
  BoundedContinuousFunction.toLp (E := ℝ) 2 (restHaar N n) ℝ (BoundedContinuousFunction.mkOfCompact f)

theorem cfgLp_smooth_dist (δ : ℝ) (f : C(RestCfg N n,ℝ)) :
    dist (BoundedContinuousFunction.toLp (E := ℝ) 2 (restHaar N n) ℝ (cfgSmoothMap δ f)) (cfgLp f) =
      Real.sqrt (∫ u : RestCfg N n, (cfgSmooth δ f u-f u)^2 ∂restHaar N n) := by
  rw [dist_eq_norm,cfgLp,← map_sub,← Real.sqrt_sq (norm_nonneg _),
    ← real_inner_self_eq_norm_sq, BoundedContinuousFunction.inner_toLp]
  simp [cfgSmoothMap,pow_two]

def cfgGraphBall (N n : ℕ) : Set (Lp ℝ 2 (restHaar N (n+1))) :=
  {z | ∃ f : RestState N (n+1), (∫ x, (f.wave x)^2 ∂restHaar N (n+1)) ≤ 1 ∧
    cfgAxisEnergy f.grad ≤ 1 ∧ cfgLp ⟨f.wave,f.cont⟩ = z}

theorem cfgGraphBall_totallyBounded (hN : 0 < N) : TotallyBounded (cfgGraphBall N n) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨δ,hδ,hloc⟩ := cfgSmooth_uniform (N := N) (n := n) hN (show 0<ε/3 by positivity)
  let A := (BoundedContinuousFunction.toLp (E := ℝ) 2 (restHaar N (n+1)) ℝ) ''
    closure (cfgSmoothFamily N (n+1) δ)
  have hcA : IsCompact A :=
    (cfgSmoothFamily_compact δ).image
      (BoundedContinuousFunction.toLp (E := ℝ) 2 (restHaar N (n+1)) ℝ).continuous
  obtain ⟨T,hT,hcover⟩ := Metric.totallyBounded_iff.mp hcA.totallyBounded (ε/3) (by positivity)
  refine ⟨T,hT,?_⟩
  intro z hz
  obtain ⟨f,hf,hE,heq⟩ := hz
  let F : C(RestCfg N (n+1),ℝ) := ⟨f.wave,f.cont⟩
  let w := BoundedContinuousFunction.toLp (E := ℝ) 2 (restHaar N (n+1)) ℝ (cfgSmoothMap δ F)
  have hwA : w ∈ A := ⟨cfgSmoothMap δ F,subset_closure ⟨F,hf,rfl⟩,rfl⟩
  obtain ⟨t,ht,htw⟩ := Set.mem_iUnion₂.mp (hcover hwA)
  have hzw : dist w z ≤ ε/3 := by
    rw [← heq]
    change dist w (cfgLp F) ≤ ε/3
    rw [cfgLp_smooth_dist]
    have h := hloc f
    have hh := h.trans (mul_le_mul_of_nonneg_left hE (sq_nonneg _))
    exact (Real.sqrt_le_sqrt hh).trans_eq (by rw [mul_one,Real.sqrt_sq (by positivity)])
  apply Set.mem_iUnion₂.mpr
  refine ⟨t,ht,?_⟩
  rw [Metric.mem_ball] at htw ⊢
  have htri := dist_triangle z w t
  rw [dist_comm z w] at htri
  linarith

end SUNRigidity
end YMMassGap
