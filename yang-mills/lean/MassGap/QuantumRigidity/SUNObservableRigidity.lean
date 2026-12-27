module

public import MassGap.QuantumRigidity.SUNPlaquettePoisson
public import MassGap.QuantumRigidity.SUNWeakForm

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open MeasureTheory Set Real Topology Matrix
open YMMassGap.SUNRigidity
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
open YMMassGap.QuantumRigidity.SUNPlaquetteComm
open YMMassGap.QuantumRigidity.SUNPlaquettePoisson
namespace YMMassGap.QuantumRigidity.SUNObservableRigidity

variable {N : ℕ} [Fact (2 ≤ N)] {n r k : ℕ}

private theorem cint {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The selected-link restriction of the original form domain. -/
structure FirstState (N : ℕ) where
  wave : SUN N → ℝ
  grad : Axis N → SUN N → ℝ
  cont : Continuous wave
  grad_cont : ∀ i, Continuous (grad i)
  deriv_eq : ∀ i u, HasDerivAt (fun t : ℝ => wave (axisPath N i t*u)) (grad i u) 0

def FirstState.mass (f : FirstState N) : ℝ := ∫ u, f.wave u^2 ∂(sunHaar N)
def FirstState.kin (f : FirstState N) : ℝ :=
  ∫ u, ∑ i : Axis N, f.grad i u ^ 2 ∂(sunHaar N)

theorem weighted_laplace_ibp (f : FirstState N) (g : TwiceState N) :
    (∫ u : SUN N, linkLaplace g.wave u * f.wave u^2 ∂sunHaar N) =
      ∫ u : SUN N, 2 * ∑ i : Axis N, g.first i u * f.wave u * f.grad i u ∂sunHaar N := by
  have hi (i : Axis N) : Integrable (fun u => g.second i u*f.wave u^2) (sunHaar N) :=
    cint ((g.second_cont i).mul (f.cont.pow 2))
  have hj (i : Axis N) : Integrable (fun u => 2*(g.first i u*f.wave u*f.grad i u)) (sunHaar N) :=
    cint (continuous_const.mul (((g.first_cont i).mul f.cont).mul (f.grad_cont i)))
  have hb (i : Axis N) : (∫ u, g.second i u*f.wave u^2 ∂sunHaar N) =
      -(∫ u, 2*(g.first i u*f.wave u*f.grad i u) ∂sunHaar N) := by
    have hh := sunHaar_left_ibp i ((g.first_cont i).mul (f.cont.pow 2))
      (((g.second_cont i).mul (f.cont.pow 2)).add
        (continuous_const.mul (((g.first_cont i).mul f.cont).mul (f.grad_cont i))))
      (G := fun u => g.first i u*f.wave u^2)
      (G' := fun u => g.second i u*f.wave u^2+2*(g.first i u*f.wave u*f.grad i u))
      (fun u => by
        have h := (g.second_eq i u).mul ((f.deriv_eq i u).pow 2)
        apply h.congr_deriv
        simp only [Pi.pow_apply,axisPath_zero,one_mul]
        ring)
    rw [integral_add (f := fun u => g.second i u*f.wave u^2)
      (g := fun u => 2*(g.first i u*f.wave u*f.grad i u)) (hi i) (hj i)] at hh
    linarith
  have hf : (fun u => linkLaplace g.wave u*f.wave u^2) =
      fun u => -(∑ i : Axis N, g.second i u*f.wave u^2) := by
    funext u
    rw [g.laplace,neg_mul,Finset.sum_mul]
  rw [hf,integral_neg,integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [hb,Finset.sum_neg_distrib,neg_neg]
  rw [show (fun u : SUN N => 2*∑ i : Axis N, g.first i u*f.wave u*f.grad i u) =
    fun u => ∑ i : Axis N, 2*(g.first i u*f.wave u*f.grad i u) by
      funext u; rw [Finset.mul_sum]]
  rw [integral_finsetSum _ (fun i _ => hj i)]

private theorem young_abs {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    |2*a*b| ≤ t*a^2+b^2/t := by
  have hplus : -(t*a^2+b^2/t) ≤ 2*a*b := by
    apply (mul_le_mul_iff_right₀ ht).mp
    have h := sq_nonneg (t*a+b)
    have hdiv : t*(b^2/t) = b^2 := by field_simp
    rw [mul_neg,mul_add,hdiv]
    nlinarith only [h]
  have hminus : 2*a*b ≤ t*a^2+b^2/t := by
    apply (mul_le_mul_iff_right₀ ht).mp
    have h := sq_nonneg (t*a-b)
    have hdiv : t*(b^2/t) = b^2 := by field_simp
    rw [mul_add,hdiv]
    nlinarith only [h]
  exact abs_le.mpr ⟨hplus,hminus⟩

/-- For any actual twice-axis-differentiable observable with a bounded
gradient, a local physical wave's expectation of its Laplacian is controlled
by its own link electric energy, with no global Haar Poincare premise. -/
theorem weighted_laplace_bound (f : FirstState N) (g : TwiceState N)
    (B t : ℝ) (ht : 0 < t) (hB : ∀ u, ∑ i : Axis N, (g.first i u)^2 ≤ B) :
    |∫ u : SUN N, linkLaplace g.wave u*f.wave u^2 ∂sunHaar N| ≤
      t*B*f.mass+f.kin/t := by
  rw [weighted_laplace_ibp]
  have hpt (u : SUN N) :
      |2*∑ i : Axis N, g.first i u*f.wave u*f.grad i u| ≤
        t*B*f.wave u^2 + (∑ i : Axis N, f.grad i u^2)/t := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i : Axis N, |2*(g.first i u*f.wave u*f.grad i u)| := by
        rw [← Real.norm_eq_abs]
        simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ
          (fun i : Axis N => 2*(g.first i u*f.wave u*f.grad i u))
      _ ≤ ∑ i : Axis N, (t*(g.first i u*f.wave u)^2+(f.grad i u)^2/t) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [mul_assoc] using young_abs ht (g.first i u*f.wave u) (f.grad i u)
      _ = t*(∑ i : Axis N, (g.first i u)^2)*f.wave u^2 + (∑ i : Axis N, f.grad i u^2)/t := by
        simp only [mul_pow,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,← Finset.sum_div]
        ring
      _ ≤ _ := by gcongr; exact hB u
  have hI : Integrable (fun u : SUN N => 2*∑ i : Axis N,
      g.first i u*f.wave u*f.grad i u) (sunHaar N) :=
    cint (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((g.first_cont i).mul f.cont).mul (f.grad_cont i)))
  have hJ : Integrable (fun u : SUN N => t*B*f.wave u^2+
      (∑ i : Axis N, f.grad i u^2)/t) (sunHaar N) :=
    cint ((continuous_const.mul (f.cont.pow 2)).add
      ((continuous_finsetSum _ fun i _ => (f.grad_cont i).pow 2).div_const _))
  have hh := (abs_integral_le_integral_abs (μ := sunHaar N)
    (f := fun u => 2*∑ i : Axis N, g.first i u*f.wave u*f.grad i u)).trans
      (integral_mono hI.abs hJ hpt)
  rw [integral_add (f := fun u => t*B*f.wave u^2)
    (g := fun u => (∑ i : Axis N, f.grad i u^2)/t)
    (cint (continuous_const.mul (f.cont.pow 2)))
    (cint ((continuous_finsetSum _ fun i _ => (f.grad_cont i).pow 2).div_const _)),
    integral_const_mul] at hh
  simp_rw [div_eq_mul_inv,integral_mul_const] at hh
  rw [integral_const_mul]
  simpa only [FirstState.mass,FirstState.kin,div_eq_mul_inv,integral_const_mul] using hh

def meanPoisson (a : SUN N) : TwiceState N := TwiceState.scale (fundamentalCasimir N)⁻¹ (traceJet a)

theorem meanPoisson_lap (a u : SUN N) :
    linkLaplace (meanPoisson a).wave u = stapleTrace a u := by
  unfold meanPoisson
  rw [lap_scale]
  change (fundamentalCasimir N)⁻¹ * linkLaplace (stapleTrace a) u = _
  rw [staple_laplace,← mul_assoc,inv_mul_cancel₀ (fundamentalCasimir_pos N).ne',one_mul]

theorem meanPoisson_grad_bound (a u : SUN N) :
    ∑ i : Axis N, ((meanPoisson a).first i u)^2 ≤
      ((fundamentalCasimir N)⁻¹)^2*(1/(N:ℝ)) := by
  simp only [meanPoisson,TwiceState.scale,traceJet,mul_pow,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (stapleGrad_sq_le a u) (sq_nonneg _)

/-- Mean and centered second moment are controlled on the genuine form core.
The second inequality uses the explicitly solved degree-two Haar Poisson
equation rather than a full Haar Poincare inequality. -/
theorem observable_stability (N : ℕ) [Fact (2 ≤ N)] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : FirstState N) (a : SUN N) (t : ℝ), 0 < t →
      (|∫ u : SUN N, stapleTrace a u*f.wave u^2 ∂sunHaar N| ≤ t*B*f.mass+f.kin/t) ∧
      (|∫ u : SUN N, ((stapleTrace a u)^2-haarTraceVariance N)*f.wave u^2 ∂sunHaar N| ≤
        t*B*f.mass+f.kin/t) := by
  obtain ⟨B,hB,hgrad⟩ := secondPoisson_grad_bound N
  let C := max B (((fundamentalCasimir N)⁻¹)^2*(1/(N:ℝ)))
  refine ⟨C,hB.trans (le_max_left _ _),?_⟩
  intro f a t ht
  have h1 := weighted_laplace_bound f (meanPoisson a) C t ht
    (fun u => (meanPoisson_grad_bound a u).trans (le_max_right _ _))
  have h2 := weighted_laplace_bound f (secondPoisson a) C t ht
    (fun u => (hgrad a u).trans (le_max_left _ _))
  simp_rw [meanPoisson_lap] at h1
  simp_rw [secondPoisson_lap] at h2
  exact ⟨h1,h2⟩

/-- Freeze all the remaining links, without changing the original full
axis-derivative form domain. -/
def fibreState (f : FullState N n) (x : RestCfg N n) : FirstState N where
  wave := fun u => f.wave (u,x)
  grad := fun i u => f.linkGrad i (u,x)
  cont := f.cont.comp (continuous_id.prodMk continuous_const)
  grad_cont := fun i => (f.link_cont i).comp (continuous_id.prodMk continuous_const)
  deriv_eq := fun i u => f.link_deriv i u x

theorem fibre_mass_swap (f : FullState N n) :
    ∫ x, (fibreState f x).mass ∂restHaar N n = fullMass f := by
  have hi : Integrable (fun z : SUN N × RestCfg N n => f.wave z^2)
      ((sunHaar N).prod (restHaar N n)) := cint (f.cont.pow 2)
  unfold FirstState.mass fibreState fullMass restMass FullState.slice
  exact (integral_integral_swap hi).symm

theorem fibre_kin_swap (f : FullState N n) :
    ∫ x, (fibreState f x).kin ∂restHaar N n = fullLinkK f := by
  have hi : Integrable (fun z : SUN N × RestCfg N n => ∑ i : Axis N, f.linkGrad i z^2)
      ((sunHaar N).prod (restHaar N n)) :=
    cint (continuous_finsetSum _ fun i _ => (f.link_cont i).pow 2)
  unfold FirstState.kin fibreState fullLinkK
  exact (integral_integral_swap hi).symm

private theorem fibre_mass_integrable (f : FullState N n) :
    Integrable (fun x => (fibreState f x).mass) (restHaar N n) :=
  (cint (μ := (sunHaar N).prod (restHaar N n)) (f.cont.pow 2)).integral_prod_right

private theorem fibre_kin_integrable (f : FullState N n) :
    Integrable (fun x => (fibreState f x).kin) (restHaar N n) :=
  (cint (μ := (sunHaar N).prod (restHaar N n))
    (continuous_finsetSum _ fun i _ => (f.link_cont i).pow 2)).integral_prod_right

def weightedObservable (f : FullState N n) (q : SUN N × RestCfg N n → ℝ) : ℝ :=
  ∫ u : SUN N, ∫ x, q (u,x)*f.wave (u,x)^2 ∂restHaar N n ∂sunHaar N

private theorem lift_observable_bound (f : FullState N n)
    (q : SUN N × RestCfg N n → ℝ) (hq : Continuous q) (B t : ℝ) (_ht : 0 < t)
    (hfib : ∀ x : RestCfg N n,
      |∫ u : SUN N, q (u,x)*(fibreState f x).wave u^2 ∂sunHaar N| ≤
        t*B*(fibreState f x).mass+(fibreState f x).kin/t) :
    |weightedObservable f q| ≤ t*B*fullMass f+fullLinkK f/t := by
  have hi : Integrable (fun z : SUN N × RestCfg N n => q z*f.wave z^2)
      ((sunHaar N).prod (restHaar N n)) := cint (hq.mul (f.cont.pow 2))
  unfold weightedObservable
  rw [integral_integral_swap hi]
  have hI := hi.integral_prod_right
  have hm := fibre_mass_integrable f
  have hk := fibre_kin_integrable f
  have hJ : Integrable (fun x => t*B*(fibreState f x).mass+(fibreState f x).kin/t)
      (restHaar N n) := (hm.const_mul _).add (hk.div_const _)
  have hh := (abs_integral_le_integral_abs (μ := restHaar N n)
    (f := fun x => ∫ u : SUN N, q (u,x)*f.wave (u,x)^2 ∂sunHaar N)).trans
      (integral_mono hI.abs hJ hfib)
  rw [integral_add (f := fun x => t*B*(fibreState f x).mass)
    (g := fun x => (fibreState f x).kin/t) (hm.const_mul _) (hk.div_const _),
    integral_const_mul] at hh
  simp_rw [div_eq_mul_inv,integral_mul_const] at hh
  rw [fibre_mass_swap,fibre_kin_swap] at hh
  simpa only [div_eq_mul_inv] using hh

def observedTrace (M : LocalModel N n r k) (p : Fin k) (z : SUN N × RestCfg N n) : ℝ :=
  stapleTrace (M.stapleHol p z.2) z.1

theorem observedTrace_cont (M : LocalModel N n r k) (p : Fin k) :
    Continuous (observedTrace M p) :=
  continuous_normTrace.comp (((M.continuous_stapleHol p).comp continuous_snd).mul continuous_fst)

def plaquetteMean (M : LocalModel N n r k) (p : Fin k) (f : FullState N n) : ℝ :=
  weightedObservable f (observedTrace M p)

def plaquetteSquare (M : LocalModel N n r k) (p : Fin k) (f : FullState N n) : ℝ :=
  weightedObservable f (fun z => (observedTrace M p z)^2)

theorem weighted_centered_square (M : LocalModel N n r k) (p : Fin k) (f : FullState N n) :
    weightedObservable f (fun z => (observedTrace M p z)^2-haarTraceVariance N) =
      plaquetteSquare M p f-haarTraceVariance N*fullMass f := by
  have hI : Integrable (fun z : SUN N × RestCfg N n => (observedTrace M p z)^2 * f.wave z^2)
      ((sunHaar N).prod (restHaar N n)) :=
    cint (((observedTrace_cont M p).pow 2).mul (f.cont.pow 2))
  have hJ : Integrable (fun z : SUN N × RestCfg N n => f.wave z^2)
      ((sunHaar N).prod (restHaar N n)) := cint (f.cont.pow 2)
  unfold weightedObservable plaquetteSquare fullMass restMass FullState.slice
  have he (u : SUN N) :
      (∫ x, ((observedTrace M p (u,x))^2-haarTraceVariance N)*f.wave (u,x)^2 ∂restHaar N n) =
        (∫ x, (observedTrace M p (u,x))^2*f.wave (u,x)^2 ∂restHaar N n) -
          haarTraceVariance N*(∫ x, f.wave (u,x)^2 ∂restHaar N n) := by
    simp_rw [sub_mul]
    rw [integral_sub (f := fun x => (observedTrace M p (u,x))^2*f.wave (u,x)^2)
      (g := fun x => haarTraceVariance N*f.wave (u,x)^2)
      (cint (((observedTrace_cont M p).comp (continuous_const.prodMk continuous_id)).pow 2 |>.mul
        ((f.cont.comp (continuous_const.prodMk continuous_id)).pow 2)))
      ((cint ((f.cont.comp (continuous_const.prodMk continuous_id)).pow 2)).const_mul _),
      integral_const_mul]
  simp_rw [he]
  rw [integral_sub (f := fun u => ∫ x, (observedTrace M p (u,x))^2*f.wave (u,x)^2 ∂restHaar N n)
    (g := fun u => haarTraceVariance N*(∫ x, f.wave (u,x)^2 ∂restHaar N n))
    hI.integral_prod_left (hJ.integral_prod_left.const_mul _),integral_const_mul]
  rfl

/-- Volume-independent physical local moment rigidity on the original
SU(N) finite-product form domain. -/
theorem full_observable_stability (N : ℕ) [Fact (2 ≤ N)] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {n r k : ℕ} (M : LocalModel N n r k) (p : Fin k)
      (f : FullState N n) (t : ℝ), 0 < t →
      (|plaquetteMean M p f| ≤ t*B*fullMass f+fullLinkK f/t) ∧
      (|plaquetteSquare M p f-haarTraceVariance N*fullMass f| ≤ t*B*fullMass f+fullLinkK f/t) := by
  obtain ⟨B,hB,h⟩ := observable_stability N
  refine ⟨B,hB,?_⟩
  intro n r k M p f t ht
  have h1 := lift_observable_bound f (observedTrace M p) (observedTrace_cont M p) B t ht
    (fun x => (h (fibreState f x) (M.stapleHol p x) t ht).1)
  have h2 := lift_observable_bound f (fun z => (observedTrace M p z)^2-haarTraceVariance N)
    (((observedTrace_cont M p).pow 2).sub continuous_const) B t ht
    (fun x => (h (fibreState f x) (M.stapleHol p x) t ht).2)
  rw [weighted_centered_square] at h2
  exact ⟨h1,h2⟩

theorem haarTraceVariance_le_one (N : ℕ) [Fact (2 ≤ N)] : haarTraceVariance N ≤ 1 := by
  unfold haarTraceVariance
  split_ifs
  · norm_num
  · have h : 2 ≤ N := Fact.out
    have hh : (2:ℝ) ≤ N := by exact_mod_cast h
    apply (div_le_iff₀ (by positivity : 0 < 2*(N:ℝ)^2)).2
    nlinarith

/-- All genuine normalized near-bottom states at a group-dependent,
volume-independent strong-coupling threshold exhibit a positive
normalized fundamental plaquette variance. This proof bypasses the
unproved general SU(N) Haar Poincare comparison. -/
theorem strong_form_plaquette_variance (N : ℕ) [Fact (2 ≤ N)] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {n r k : ℕ} (M : LocalModel N n r k) (p : Fin k)
      (κ J b : ℝ), 0 < κ → 0 ≤ J → ∀ f : FullState N n,
      fullMass f=1 → fullEnergy M κ J f ≤ fullBottom M κ J+b →
      b+J*(k:ℝ) ≤ κ*ε →
      haarTraceVariance N/2 ≤ plaquetteSquare M p f-(plaquetteMean M p f)^2 := by
  obtain ⟨B,hB,hstab⟩ := full_observable_stability N
  let σ := haarTraceVariance N
  have hσ : 0 < σ := haarTraceVariance_pos N
  have hσ1 : σ ≤ 1 := haarTraceVariance_le_one N
  let t := σ/(8*(B+1))
  have ht : 0 < t := by dsimp [t]; positivity
  let ε := t*σ/8
  have heps : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε,heps,?_⟩
  intro n r k M p κ J b hκ hJ f hm he hsmall
  have hk := strong_form_low_energy M κ J b hκ.le hJ f hm he
  have hk' : fullLinkK f ≤ ε := (mul_le_mul_iff_right₀ hκ).mp (hk.trans hsmall)
  have htB : t*B ≤ σ/8 := by
    dsimp [t]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show (0:ℝ)<8*(B+1) by positivity)).2
    nlinarith
  have hkt : fullLinkK f/t ≤ σ/8 := by
    apply (div_le_iff₀ ht).2
    exact hk'.trans_eq (by dsimp [ε]; ring)
  obtain ⟨hm1,hm2⟩ := hstab M p f t ht
  rw [hm,mul_one] at hm1 hm2
  have hm1' : |plaquetteMean M p f| ≤ σ/4 := by linarith
  have hm2' : |plaquetteSquare M p f-σ| ≤ σ/4 := by
    linarith
  have hsq : (plaquetteMean M p f)^2 ≤ σ/4 := by
    calc
      _ ≤ (σ/4)^2 := sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : 0≤σ/4)]; exact hm1')
      _ ≤ σ/4 := by nlinarith
  linarith [(abs_le.mp hm2').1]

/-- Scalar multiplication of the actual smooth form domain. -/
def scaleState (c : ℝ) (f : FullState N n) : FullState N n where
  wave := fun z => c*f.wave z
  linkGrad := fun i z => c*f.linkGrad i z
  restGrad := fun e i z => c*f.restGrad e i z
  cont := continuous_const.mul f.cont
  link_cont := fun i => continuous_const.mul (f.link_cont i)
  rest_cont := fun e i => continuous_const.mul (f.rest_cont e i)
  link_deriv := fun i u x => (f.link_deriv i u x).const_mul c
  rest_deriv := fun e i u x => (f.rest_deriv e i u x).const_mul c

theorem scaleState_mass (c : ℝ) (f : FullState N n) :
    fullMass (scaleState c f)=c^2*fullMass f := by
  simp_rw [fullMass,restMass,FullState.slice,scaleState,mul_pow,integral_const_mul]

theorem scaleState_linkK (c : ℝ) (f : FullState N n) :
    fullLinkK (scaleState c f)=c^2*fullLinkK f := by
  simp_rw [fullLinkK,scaleState,mul_pow,← Finset.mul_sum,integral_const_mul]

theorem scaleState_energy (M : LocalModel N n r k) (κ J c : ℝ) (f : FullState N n) :
    fullEnergy M κ J (scaleState c f)=c^2*fullEnergy M κ J f := by
  have he (u : SUN N) :
      frozenEnergy M κ J u ((scaleState c f).slice u) =
        c^2*frozenEnergy M κ J u (f.slice u) := by
    have hh : (fun x => frozenDensity M κ J u ((scaleState c f).slice u) x) =
      fun x => c^2*frozenDensity M κ J u (f.slice u) x := by
      funext x
      unfold frozenDensity restDensity FullState.slice scaleState
      simp_rw [mul_pow,← Finset.mul_sum]
      ring
    unfold frozenEnergy
    rw [hh,integral_const_mul]
  unfold fullEnergy
  rw [scaleState_linkK]
  simp_rw [he,integral_const_mul]
  ring

/-- An actual normalized differentiable state arbitrarily close to the
independently defined finite-volume variational energy bottom. -/
theorem exists_normalized_near_bottom (M : LocalModel N n r k) (κ J b : ℝ)
    (hb : 0 < b) :
    ∃ f : FullState N n, fullMass f=1 ∧ fullEnergy M κ J f < fullBottom M κ J+b := by
  have hlt : fullBottom M κ J < fullBottom M κ J+b := by linarith
  obtain ⟨v,hv,hvlt⟩ := exists_lt_of_csInf_lt (fullRayleigh_nonempty M κ J) hlt
  obtain ⟨f,hf,rfl⟩ := hv
  let c := 1/Real.sqrt (fullMass f)
  have hc : c^2 = 1/fullMass f := by
    unfold c
    rw [div_pow,one_pow,Real.sq_sqrt hf.le]
  refine ⟨scaleState c f, ?_, ?_⟩
  · rw [scaleState_mass,hc]
    field_simp
  · rw [scaleState_energy,hc]
    convert hvlt using 1
    ring


/-- Genuine normalized low-energy form states with nonzero physical
plaquette fluctuations exist for every SU(N), at a threshold independent
of the number of links. No assumed Poincare constant or spectral theorem. -/
theorem exists_strong_form_plaquette_fluctuation (N : ℕ) [Fact (2 ≤ N)] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {n r k : ℕ} (M : LocalModel N n r k) (p : Fin k)
      (κ J : ℝ), 0 < κ → 0 < J → J+J*(k:ℝ) ≤ κ*ε →
      ∃ f : FullState N n, fullMass f=1 ∧ fullEnergy M κ J f < fullBottom M κ J+J ∧
        haarTraceVariance N/2 ≤ plaquetteSquare M p f-(plaquetteMean M p f)^2 := by
  obtain ⟨ε,hε,h⟩ := strong_form_plaquette_variance N
  refine ⟨ε,hε,?_⟩
  intro n r k M p κ J hκ hJ hsmall
  obtain ⟨f,hm,he⟩ := exists_normalized_near_bottom M κ J J hJ
  exact ⟨f,hm,he,h M p κ J J hκ hJ.le f hm he.le hsmall⟩


def complexObservable (f : ComplexFullState N n) (q : SUN N × RestCfg N n → ℝ) : ℝ :=
  weightedObservable f.re q + weightedObservable f.im q

theorem complexObservable_eq (f : ComplexFullState N n) (q : SUN N × RestCfg N n → ℝ)
    (hq : Continuous q) :
    complexObservable f q =
      ∫ u : SUN N, ∫ x, q (u,x)*Complex.normSq (f.wave (u,x)) ∂restHaar N n ∂sunHaar N := by
  have hre : Integrable (fun z : SUN N × RestCfg N n => q z*f.re.wave z^2)
      ((sunHaar N).prod (restHaar N n)) := cint (hq.mul (f.re.cont.pow 2))
  have him : Integrable (fun z : SUN N × RestCfg N n => q z*f.im.wave z^2)
      ((sunHaar N).prod (restHaar N n)) := cint (hq.mul (f.im.cont.pow 2))
  have hpt (z : SUN N × RestCfg N n) :
      q z*Complex.normSq (f.wave z) = q z*f.re.wave z^2+q z*f.im.wave z^2 := by
    simp [ComplexFullState.wave,Complex.normSq_apply,pow_two]
    ring
  simp_rw [hpt]
  have he (u : SUN N) :
      (∫ x, q (u,x)*f.re.wave (u,x)^2+q (u,x)*f.im.wave (u,x)^2 ∂restHaar N n) =
      (∫ x, q (u,x)*f.re.wave (u,x)^2 ∂restHaar N n)+
      (∫ x, q (u,x)*f.im.wave (u,x)^2 ∂restHaar N n) :=
    integral_add (f := fun x => q (u,x)*f.re.wave (u,x)^2)
      (g := fun x => q (u,x)*f.im.wave (u,x)^2)
      (cint ((hq.comp (continuous_const.prodMk continuous_id)).mul
        ((f.re.cont.comp (continuous_const.prodMk continuous_id)).pow 2)))
      (cint ((hq.comp (continuous_const.prodMk continuous_id)).mul
        ((f.im.cont.comp (continuous_const.prodMk continuous_id)).pow 2)))
  simp_rw [he]
  rw [integral_add (f := fun u => ∫ x, q (u,x)*f.re.wave (u,x)^2 ∂restHaar N n)
    (g := fun u => ∫ x, q (u,x)*f.im.wave (u,x)^2 ∂restHaar N n)
    hre.integral_prod_left him.integral_prod_left]
  rfl

def complexPlaquetteMean (M : LocalModel N n r k) (p : Fin k) (f : ComplexFullState N n) :=
  complexObservable f (observedTrace M p)

def complexPlaquetteSquare (M : LocalModel N n r k) (p : Fin k) (f : ComplexFullState N n) :=
  complexObservable f (fun z => (observedTrace M p z)^2)

theorem complex_observable_stability (N : ℕ) [Fact (2 ≤ N)] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {n r k : ℕ} (M : LocalModel N n r k) (p : Fin k)
      (f : ComplexFullState N n) (t : ℝ), 0 < t →
      (|complexPlaquetteMean M p f| ≤ t*B*complexMass f+complexLinkK f/t) ∧
      (|complexPlaquetteSquare M p f-haarTraceVariance N*complexMass f| ≤
        t*B*complexMass f+complexLinkK f/t) := by
  obtain ⟨B,hB,h⟩ := full_observable_stability N
  refine ⟨B,hB,?_⟩
  intro n r k M p f t ht
  obtain ⟨h1,h2⟩ := h M p f.re t ht
  obtain ⟨h3,h4⟩ := h M p f.im t ht
  unfold complexPlaquetteMean complexPlaquetteSquare complexObservable complexMass complexLinkK
  change |plaquetteMean M p f.re+plaquetteMean M p f.im| ≤ _ ∧
    |plaquetteSquare M p f.re+plaquetteSquare M p f.im-haarTraceVariance N*(fullMass f.re+fullMass f.im)| ≤ _
  constructor
  · have hh := (abs_add_le (plaquetteMean M p f.re) (plaquetteMean M p f.im)).trans (add_le_add h1 h3)
    convert hh using 1; ring
  · rw [show plaquetteSquare M p f.re+plaquetteSquare M p f.im-
      haarTraceVariance N*(fullMass f.re+fullMass f.im) =
      (plaquetteSquare M p f.re-haarTraceVariance N*fullMass f.re)+
      (plaquetteSquare M p f.im-haarTraceVariance N*fullMass f.im) by ring]
    have hh := (abs_add_le _ _).trans (add_le_add h2 h4)
    convert hh using 1; ring

/-- All true complex near-bottom states at the same group-dependent
volume-independent threshold have strictly positive plaquette variance. -/
theorem complex_strong_form_plaquette_variance (N : ℕ) [Fact (2 ≤ N)] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {n r k : ℕ} (M : LocalModel N n r k) (p : Fin k)
      (κ J b : ℝ), 0 < κ → 0 ≤ J → ∀ f : ComplexFullState N n,
      complexMass f=1 → complexEnergy M κ J f ≤ complexBottom M κ J+b →
      b+J*(k:ℝ) ≤ κ*ε →
      haarTraceVariance N/2 ≤ complexPlaquetteSquare M p f-(complexPlaquetteMean M p f)^2 := by
  obtain ⟨B,hB,hstab⟩ := complex_observable_stability N
  let σ := haarTraceVariance N
  have hσ : 0 < σ := haarTraceVariance_pos N
  have hσ1 : σ ≤ 1 := haarTraceVariance_le_one N
  let t := σ/(8*(B+1))
  have ht : 0 < t := by dsimp [t]; positivity
  let ε := t*σ/8
  have heps : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε,heps,?_⟩
  intro n r k M p κ J b hκ hJ f hm he hsmall
  have hk := complex_strong_form_relative M κ J hκ.le hJ f
  rw [← complexBottom_eq_real M κ J hκ.le hJ,hm,mul_one,mul_one] at hk
  have hk' : complexLinkK f ≤ ε := (mul_le_mul_iff_right₀ hκ).mp (by linarith)
  have htB : t*B ≤ σ/8 := by
    dsimp [t]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show (0:ℝ)<8*(B+1) by positivity)).2
    nlinarith
  have hkt : complexLinkK f/t ≤ σ/8 := by
    apply (div_le_iff₀ ht).2
    exact hk'.trans_eq (by dsimp [ε]; ring)
  obtain ⟨hm1,hm2⟩ := hstab M p f t ht
  rw [hm,mul_one] at hm1 hm2
  have hm1' : |complexPlaquetteMean M p f| ≤ σ/4 := by linarith
  have hm2' : |complexPlaquetteSquare M p f-σ| ≤ σ/4 := by linarith
  have hsq : (complexPlaquetteMean M p f)^2 ≤ σ/4 := by
    calc
      _ ≤ (σ/4)^2 := sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : 0≤σ/4)]; exact hm1')
      _ ≤ σ/4 := by nlinarith
  linarith [(abs_le.mp hm2').1]


end YMMassGap.QuantumRigidity.SUNObservableRigidity
