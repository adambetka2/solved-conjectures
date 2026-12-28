module

public import MassGap.QuantumRigidity.SUNHaarIntegration
public import MassGap.QuantumRigidity.FlowProduct
public import MassGap.QuantumRigidity.PrincipalLog
public import MassGap.QuantumRigidity.SU2HaarPath
public import Mathlib.MeasureTheory.Function.L2Space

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

theorem axis_continuous (i : Axis N) : Continuous (axisPath N i) := by
  apply Continuous.subtype_mk
  exact continuous_iff_continuousAt.mpr fun t => (lieFlow_deriv (sunLieBasis N i) t).continuousAt

private theorem cont_haar_integrable {f : SUN N → ℝ} (hf : Continuous f) : Integrable f (sunHaar N) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem path_hasDeriv (i : Axis N) (f g : SUN N → ℝ)
    (hd : ∀ u, HasDerivAt (fun t : ℝ => f (axisPath N i t*u)) (g u) 0)
    (u : SUN N) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (axisPath N i s*u)) (g (axisPath N i t*u)) t := by
  have hst : HasDerivAt (fun s : ℝ => s-t) 1 t := by simpa using (hasDerivAt_id t).sub_const t
  have h0 : HasDerivAt (fun s : ℝ => f (axisPath N i s*(axisPath N i t*u))) (g (axisPath N i t*u)) (t-t) := by
    simpa only [sub_self] using hd (axisPath N i t*u)
  have hh := HasDerivAt.comp (h₂ := fun s : ℝ => f (axisPath N i s*(axisPath N i t*u))) (h := fun s : ℝ => s-t) t h0 hst
  have heq : (fun s : ℝ => f (axisPath N i (s-t)*(axisPath N i t*u))) =
      fun s => f (axisPath N i s*u) := by
    funext s
    rw [← mul_assoc, ← axisPath_add, sub_add_cancel]
  simpa only [Function.comp_def, mul_one, heq] using hh

theorem path_pointwise_sq (i : Axis N) (f g : SUN N → ℝ)
    (hg : Continuous g)
    (hd : ∀ u, HasDerivAt (fun t : ℝ => f (axisPath N i t*u)) (g u) 0)
    (u : SUN N) (t : ℝ) (ht : 0 ≤ t) :
    (f (axisPath N i t*u)-f u)^2 ≤ t*(∫ s in (0:ℝ)..t, g (axisPath N i s*u)^2) := by
  have hc : Continuous (fun s : ℝ => g (axisPath N i s*u)) :=
    hg.comp ((axis_continuous i).mul continuous_const)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => path_hasDeriv i f g hd u s) (hc.intervalIntegrable 0 t)
  rw [axisPath_zero,one_mul] at hFTC
  rw [← hFTC]
  exact YMMassGap.QuantumRigidity.SU2HaarPath.square_interval _ hc t ht

theorem step_sq_pos (i : Axis N) (f g : SUN N → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ u, HasDerivAt (fun t : ℝ => f (axisPath N i t*u)) (g u) 0)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ u : SUN N, (f (axisPath N i t*u)-f u)^2 ∂(sunHaar N)) ≤
      t^2*(∫ u : SUN N, g u^2 ∂(sunHaar N)) := by
  have hc : Continuous (fun z : ℝ × SUN N => g (axisPath N i z.1*z.2)^2) :=
    (hg.comp (((axis_continuous i).comp continuous_fst).mul continuous_snd)).pow 2
  have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 t)) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,uIoc_of_le ht,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hg.pow 2).continuousOn
  have hi : Integrable (fun z : ℝ × SUN N => g (axisPath N i z.1*z.2)^2)
      ((volume.restrict (Set.uIoc 0 t)).prod (sunHaar N)) :=
    Integrable.of_bound hc.aestronglyMeasurable C (Eventually.of_forall fun z => hC _ (mem_univ _))
  have hi' := hi.integral_prod_right
  rw [uIoc_of_le ht] at hi'
  have hI : Integrable (fun u : SUN N => ∫ s in (0:ℝ)..t, g (axisPath N i s*u)^2) (sunHaar N) := by
    simpa only [intervalIntegral.integral_of_le ht] using hi'
  have hh := integral_mono
    (cont_haar_integrable (((hf.comp (continuous_const.mul continuous_id)).sub hf).pow 2))
    (hI.const_mul t) (fun u => path_pointwise_sq i f g hg hd u t ht)
  rw [integral_const_mul, ← intervalIntegral_integral_swap hi] at hh
  simp_rw [integral_mul_left_eq_self (μ := sunHaar N) (f := fun u => g u^2)] at hh
  rw [intervalIntegral.integral_const] at hh
  simp only [sub_zero,smul_eq_mul] at hh
  change (∫ u : SUN N, (f (axisPath N i t*u)-f u)^2 ∂(sunHaar N)) ≤
    t*(t*(∫ u : SUN N, g u^2 ∂(sunHaar N))) at hh
  nlinarith

theorem step_sq (i : Axis N) (f g : SUN N → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ u, HasDerivAt (fun t : ℝ => f (axisPath N i t*u)) (g u) 0)
    (t : ℝ) :
    (∫ u : SUN N, (f (axisPath N i t*u)-f u)^2 ∂(sunHaar N)) ≤
      t^2*(∫ u : SUN N, g u^2 ∂(sunHaar N)) := by
  by_cases ht : 0 ≤ t
  · exact step_sq_pos i f g hf hg hd t ht
  · have hh := step_sq_pos i f g hf hg hd (-t) (by linarith)
    have heq : (∫ u : SUN N, (f (axisPath N i t*u)-f u)^2 ∂(sunHaar N)) =
        ∫ u : SUN N, (f (axisPath N i (-t)*u)-f u)^2 ∂(sunHaar N) := by
      rw [← integral_mul_left_eq_self (μ := sunHaar N) (fun u => (f (axisPath N i t*u)-f u)^2) (axisPath N i (-t))]
      have hfun : (fun u : SUN N => (f (axisPath N i t*(axisPath N i (-t)*u))-f (axisPath N i (-t)*u))^2) =
          fun u => (f (axisPath N i (-t)*u)-f u)^2 := by
        funext u
        rw [← mul_assoc, ← axisPath_add, add_neg_cancel, axisPath_zero,one_mul]
        ring
      rw [hfun]
    rw [heq]
    simpa [sq] using hh

def translateNorm (f : SUN N → ℝ) (a : SUN N) : ℝ :=
  Real.sqrt (∫ u : SUN N, (f (a*u)-f u)^2 ∂sunHaar N)

theorem translateNorm_continuous (f : SUN N → ℝ) (hf : Continuous f) :
    Continuous (translateNorm f) := by
  apply Continuous.sqrt
  have hc : Continuous (Function.uncurry (fun a u : SUN N => (f (a*u)-f u)^2)) := by
    change Continuous (fun z : SUN N × SUN N => (f (z.1*z.2)-f z.2)^2)
    fun_prop
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := sunHaar N) hc
      (s := Set.univ) isCompact_univ)

private theorem norm_toLp_eq (f : C(SUN N, ℝ)) :
    ‖ContinuousMap.toLp 2 (sunHaar N) ℝ f‖ =
      Real.sqrt (∫ u : SUN N, (f u)^2 ∂sunHaar N) := by
  rw [← Real.sqrt_sq (norm_nonneg (ContinuousMap.toLp 2 (sunHaar N) ℝ f)),
    ← real_inner_self_eq_norm_sq, ContinuousMap.inner_toLp]
  simp [pow_two]

theorem translateNorm_mul (f : SUN N → ℝ) (hf : Continuous f) (a b : SUN N) :
    translateNorm f (a*b) ≤ translateNorm f a + translateNorm f b := by
  let d : C(SUN N,ℝ) := ⟨fun u => f (a*(b*u))-f (b*u), by fun_prop⟩
  let e : C(SUN N,ℝ) := ⟨fun u => f (b*u)-f u, by fun_prop⟩
  have heq : translateNorm f (a*b) = ‖ContinuousMap.toLp 2 (sunHaar N) ℝ (d+e)‖ := by
    rw [norm_toLp_eq]
    unfold translateNorm
    congr 1
    apply integral_congr_ae
    filter_upwards with u
    change (f ((a*b)*u)-f u)^2 = ((f (a*(b*u))-f (b*u))+(f (b*u)-f u))^2
    rw [mul_assoc]; ring
  have hd : ‖ContinuousMap.toLp 2 (sunHaar N) ℝ d‖ = translateNorm f a := by
    rw [norm_toLp_eq]
    unfold translateNorm
    congr 1
    exact integral_mul_left_eq_self (μ := sunHaar N) (fun u => (f (a*u)-f u)^2) b
  have he : ‖ContinuousMap.toLp 2 (sunHaar N) ℝ e‖ = translateNorm f b := norm_toLp_eq e
  rw [heq, ← hd, ← he, map_add]
  exact norm_add_le _ _

theorem translateNorm_one (f : SUN N → ℝ) : translateNorm f 1 = 0 := by
  simp [translateNorm]

theorem translateNorm_pow (f : SUN N → ℝ) (hf : Continuous f) (a : SUN N) (n : ℕ) :
    translateNorm f (a^n) ≤ (n:ℝ)*translateNorm f a := by
  induction n with
  | zero => simp [translateNorm_one]
  | succ n ih =>
    rw [pow_succ]
    calc
      _ ≤ translateNorm f (a^n)+translateNorm f a := translateNorm_mul f hf _ _
      _ ≤ _ := by push_cast; linarith

theorem translateNorm_axis (f : SUN N → ℝ) (g : Axis N → SUN N → ℝ)
    (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (hd : ∀ i u, HasDerivAt (fun t : ℝ => f (axisPath N i t*u)) (g i u) 0)
    (i : Axis N) (t : ℝ) :
    translateNorm f (axisPath N i t) ≤ |t| *Real.sqrt (∫ u : SUN N, (g i u)^2 ∂sunHaar N) := by
  unfold translateNorm
  calc
    _ ≤ Real.sqrt (t^2*(∫ u : SUN N, (g i u)^2 ∂sunHaar N)) :=
      Real.sqrt_le_sqrt (step_sq i f (g i) hf (hg i) (hd i) t)
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

theorem scaled_axis_flow (i : Axis N) (a t : ℝ) :
    lieFlow (a • sunLieBasis N i) t = axisPath N i (t*a) := by
  apply Subtype.ext
  change NormedSpace.exp (t • (a • (sunLieBasis N i).val)) =
    NormedSpace.exp ((t*a) • (sunLieBasis N i).val)
  rw [smul_smul]

theorem translateNorm_list (f : SUN N → ℝ) (g : Axis N → SUN N → ℝ)
    (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (hd : ∀ i u, HasDerivAt (fun t : ℝ => f (axisPath N i t*u)) (g i u) 0)
    (xs : List (Axis N × ℝ)) (t : ℝ) :
    translateNorm f (flowProduct (xs.map (fun ia => ia.2 • sunLieBasis N ia.1)) t) ≤
      |t| * (xs.map (fun ia => |ia.2| * Real.sqrt (∫ u : SUN N, (g ia.1 u)^2 ∂sunHaar N))).sum := by
  induction xs with
  | nil => simp [flowProduct_nil,translateNorm_one]
  | cons ia xs ih =>
    rw [List.map_cons, flowProduct_cons, scaled_axis_flow, List.map_cons,List.sum_cons]
    have h := translateNorm_axis f g hf hg hd ia.1 (t*ia.2)
    rw [abs_mul,mul_assoc] at h
    calc
      _ ≤ translateNorm f (axisPath N ia.1 (t*ia.2)) +
          translateNorm f (flowProduct (xs.map (fun ia => ia.2 • sunLieBasis N ia.1)) t) :=
        translateNorm_mul f hf _ _
      _ ≤ _ := by rw [mul_add]; linarith

def axisEnergy (g : Axis N → SUN N → ℝ) : ℝ :=
  ∑ i, ∫ u : SUN N, (g i u)^2 ∂sunHaar N

theorem axisEnergy_nonneg (g : Axis N → SUN N → ℝ) : 0 ≤ axisEnergy g :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem translateNorm_flow (f : SUN N → ℝ) (g : Axis N → SUN N → ℝ)
    (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (hd : ∀ i u, HasDerivAt (fun t : ℝ => f (axisPath N i t*u)) (g i u) 0)
    (X : sunLieAlgebra N) :
    translateNorm f (lieFlow X 1) ≤ ‖X.val‖ * Real.sqrt (axisEnergy g) := by
  let a (i : Axis N) := inner ℝ (sunLieBasis N i) X
  let b (i : Axis N) := Real.sqrt (∫ u : SUN N, (g i u)^2 ∂sunHaar N)
  let xs := List.ofFn (fun i : Axis N => (i,a i))
  let ys := xs.map (fun ia => ia.2 • sunLieBasis N ia.1)
  have hy : ys.sum = X := by
    simp only [ys,xs,List.map_ofFn,List.sum_ofFn,Function.comp_def,a]
    exact (sunLieBasis N).sum_repr' X
  have hsum : (xs.map (fun ia => |ia.2| * b ia.1)).sum = ∑ i, |a i| * b i := by
    simp [xs,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  have hC := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |a i|) b
  simp only [sq_abs] at hC
  have ha : ∑ i, a i^2 = ‖X.val‖^2 := (sunLieBasis N).sum_sq_inner_right X
  have hb : ∑ i, b i^2 = axisEnergy g := by
    unfold axisEnergy
    congr 1; funext i
    exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  rw [ha,hb] at hC
  have hC' : (∑ i, |a i| * b i) ≤ ‖X.val‖ * Real.sqrt (axisEnergy g) := by
    have hr := Real.sq_sqrt (axisEnergy_nonneg g)
    have hnorm : 0 ≤ ‖X.val‖ * Real.sqrt (axisEnergy g) := by positivity
    have hsq : (∑ i, |a i| * b i)^2 ≤ (‖X.val‖ * Real.sqrt (axisEnergy g))^2 := by
      rw [mul_pow,hr]; exact hC
    nlinarith
  have ht := flowProduct_trotter ys
  rw [hy] at ht
  have hgroup : Tendsto (fun n : ℕ => (flowProduct ys (((n+1:ℕ):ℝ)⁻¹))^(n+1)) atTop
      (𝓝 (lieFlow X 1)) := tendsto_subtype_rng.mpr ht
  apply le_of_tendsto ((translateNorm_continuous f hf).continuousAt.tendsto.comp hgroup)
  apply Eventually.of_forall
  intro n
  let t : ℝ := ((n+1:ℕ):ℝ)⁻¹
  have ht0 : 0 ≤ t := by positivity
  have h := translateNorm_list f g hf hg hd xs t
  change translateNorm f (flowProduct ys t) ≤ |t| * (xs.map (fun ia => |ia.2| * b ia.1)).sum at h
  rw [hsum,abs_of_nonneg ht0] at h
  calc
    _ ≤ ((n+1:ℕ):ℝ)*translateNorm f (flowProduct ys t) := translateNorm_pow f hf _ _
    _ ≤ ((n+1:ℕ):ℝ)*(t*(∑ i, |a i| *b i)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = ∑ i, |a i| *b i := by
      rw [← mul_assoc]
      have hne : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
      rw [show ((n+1:ℕ):ℝ)*t=1 from mul_inv_cancel₀ hne,one_mul]
    _ ≤ _ := hC'

theorem translateNorm_local (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (f : SUN N → ℝ) (g : Axis N → SUN N → ℝ)
      (_hf : Continuous f) (_hg : ∀ i, Continuous (g i))
      (_hd : ∀ i u, HasDerivAt (fun t : ℝ => f (axisPath N i t*u)) (g i u) 0)
      (U : SUN N), ‖U.val-1‖ < δ →
      translateNorm f U ≤ ε * Real.sqrt (axisEnergy g) := by
  obtain ⟨δ,hδ,hlog⟩ := sun_small_log (N := N) hN hε
  refine ⟨δ,hδ,?_⟩
  intro f g hf hg hd U hU
  obtain ⟨X,hX,hXe⟩ := hlog U hU
  rw [← hXe]
  exact (translateNorm_flow f g hf hg hd X).trans
    (mul_le_mul_of_nonneg_right hX.le (Real.sqrt_nonneg _))

end SUNRigidity
end YMMassGap
