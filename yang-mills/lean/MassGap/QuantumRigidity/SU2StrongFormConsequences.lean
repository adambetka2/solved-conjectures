module

public import MassGap.QuantumRigidity.SU2HamiltonianForm
public import MassGap.QuantumRigidity.SU2PlaquetteComm
public import MassGap.QuantumRigidity.SU2HaarPath

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators
open MeasureTheory Set Real Topology Filter
open YMMassGap.QuantumRigidity.SU2HamiltonianForm
open YMMassGap.QuantumRigidity.SU2PlaquetteComm
open YMMassGap.QuantumRigidity.SU2HaarPath

namespace YMMassGap.QuantumRigidity.SU2StrongFormConsequences

variable {n r k : ℕ}

def productHaar (n : ℕ) : Measure (SU2 × RestCfg n) :=
  su2Haar.prod (restHaar n)

instance (n : ℕ) : IsProbabilityMeasure (productHaar n) := by
  unfold productHaar; infer_instance

private theorem cont_integrable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {F : X → ℝ} (hF : Continuous F) :
    Integrable F μ := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Genuine Haar projection of the selected link onto its constant mode. -/
def linkAvg (f : FullState n) (x : RestCfg n) : ℝ :=
  ∫ u : SU2, f.wave (u,x) ∂su2Haar

theorem linkAvg_cont (f : FullState n) : Continuous (linkAvg f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn f.cont.continuousOn
  exact tendsto_integral_filter_of_dominated_convergence (μ := su2Haar) (l := 𝓝 x)
    (F := fun y : RestCfg n => fun u : SU2 => f.wave (u,y))
    (f := fun u : SU2 => f.wave (u,x)) (fun _ => C)
    (Eventually.of_forall fun y => (f.cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (Eventually.of_forall fun y => Eventually.of_forall fun u => hC (u,y) (mem_univ _))
    (integrable_const C)
    (Eventually.of_forall fun u => (f.cont.comp (continuous_const.prodMk continuous_id)).continuousAt)

def constantPart (f : FullState n) (z : SU2 × RestCfg n) : ℝ := linkAvg f z.2

theorem constantPart_cont (f : FullState n) : Continuous (constantPart f) :=
  (linkAvg_cont f).comp continuous_snd

def constantMass (f : FullState n) : ℝ :=
  ∫ z, (constantPart f z)^2 ∂productHaar n

def fluctMass (f : FullState n) : ℝ :=
  ∫ z, (f.wave z-constantPart f z)^2 ∂productHaar n

theorem fullMass_eq_prod (f : FullState n) :
    fullMass f = ∫ z, f.wave z^2 ∂productHaar n := by
  unfold fullMass restMass FullState.slice productHaar
  exact (integral_prod _ (cont_integrable (f.cont.pow 2))).symm

theorem fullLinkK_eq_prod (f : FullState n) :
    fullLinkK f = ∫ z, ∑ i : Fin 3, (f.linkGrad i z)^2 ∂productHaar n := by
  unfold fullLinkK productHaar
  exact (integral_prod _ (cont_integrable (continuous_finsetSum _ fun i _ => (f.link_cont i).pow 2))).symm

theorem constantMass_nonneg (f : FullState n) : 0 ≤ constantMass f :=
  integral_nonneg fun _ => sq_nonneg _

theorem fluctMass_nonneg (f : FullState n) : 0 ≤ fluctMass f :=
  integral_nonneg fun _ => sq_nonneg _

theorem constantMass_eq_outer (f : FullState n) :
    constantMass f = ∫ x, linkAvg f x^2 ∂restHaar n := by
  unfold constantMass productHaar constantPart
  rw [integral_prod_symm (fun z : SU2 × RestCfg n => linkAvg f z.2^2)
    (cont_integrable (((linkAvg_cont f).comp continuous_snd).pow 2))]
  simp [integral_const,probReal_univ]

theorem constant_cross (f : FullState n) :
    ∫ z, f.wave z*constantPart f z ∂productHaar n = constantMass f := by
  unfold productHaar constantPart
  rw [integral_prod_symm (fun z : SU2 × RestCfg n => f.wave z*linkAvg f z.2)
    (cont_integrable (f.cont.mul ((linkAvg_cont f).comp continuous_snd)))]
  simp_rw [integral_mul_const]
  change (∫ x, linkAvg f x*linkAvg f x ∂restHaar n) = constantMass f
  simp_rw [← pow_two]
  exact (constantMass_eq_outer f).symm

private theorem variance_expand (f : FullState n) :
    fluctMass f = fullMass f-constantMass f := by
  unfold fluctMass
  have heq : (fun z => (f.wave z-constantPart f z)^2) =
      fun z => f.wave z^2-2*(f.wave z*constantPart f z)+(constantPart f z)^2 := by funext z; ring
  rw [heq, integral_add (f := fun z => f.wave z^2-2*(f.wave z*constantPart f z))
    (g := fun z => (constantPart f z)^2)
    ((cont_integrable (f.cont.pow 2)).sub
      ((cont_integrable (f.cont.mul (constantPart_cont f))).const_mul 2))
    (cont_integrable ((constantPart_cont f).pow 2)),
    integral_sub (f := fun z => f.wave z^2) (g := fun z => 2*(f.wave z*constantPart f z))
    (cont_integrable (f.cont.pow 2)) ((cont_integrable (f.cont.mul (constantPart_cont f))).const_mul 2),
    integral_const_mul,constant_cross,← fullMass_eq_prod,constantMass]
  ring

theorem constantMass_le_mass (f : FullState n) : constantMass f ≤ fullMass f := by
  have h := fluctMass_nonneg f
  rw [variance_expand] at h
  linarith

/-- Uniform local Haar Poincaré estimate on actual entangled form states. -/
theorem fluctMass_le_kinetic (f : FullState n) :
    fluctMass f ≤ 3*Real.pi^2*fullLinkK f := by
  have hpt (x : RestCfg n) :
      (∫ u : SU2, (f.wave (u,x)-linkAvg f x)^2 ∂su2Haar) ≤
        3*Real.pi^2*(∫ u : SU2, ∑ i : Fin 3, (f.linkGrad i (u,x))^2 ∂su2Haar) := by
    have hh := haar_poincare (fun u => f.wave (u,x)) (fun i u => f.linkGrad i (u,x))
      (f.cont.comp (continuous_id.prodMk continuous_const))
      (fun i => (f.link_cont i).comp (continuous_id.prodMk continuous_const))
      (fun i u => f.link_deriv i u x)
    unfold axisEnergy at hh
    rw [← integral_finsetSum (s := Finset.univ) (f := fun i (u : SU2) => f.linkGrad i (u,x)^2)
      (fun i _ => cont_integrable (((f.link_cont i).comp (continuous_id.prodMk continuous_const)).pow 2))] at hh
    exact hh
  have hv : Integrable (fun z : SU2×RestCfg n => (f.wave z-constantPart f z)^2) (productHaar n) :=
    cont_integrable ((f.cont.sub (constantPart_cont f)).pow 2)
  have hk : Integrable (fun z : SU2×RestCfg n => ∑ i : Fin 3, (f.linkGrad i z)^2) (productHaar n) :=
    cont_integrable (continuous_finsetSum _ fun i _ => (f.link_cont i).pow 2)
  have hh := integral_mono hv.integral_prod_right (hk.integral_prod_right.const_mul (3*Real.pi^2)) hpt
  rw [integral_const_mul] at hh
  change (∫ x, ∫ u : SU2, (f.wave (u,x)-constantPart f (u,x))^2 ∂su2Haar ∂restHaar n) ≤
    3*Real.pi^2*(∫ x, ∫ u : SU2, ∑ i : Fin 3, (f.linkGrad i (u,x))^2 ∂su2Haar ∂restHaar n) at hh
  rw [← integral_prod_symm _ hv, ← integral_prod_symm _ hk] at hh
  exact hh.trans_eq (by rw [fullLinkK_eq_prod]; rfl)

/-- The selected-link vacuum-mode mass loss for any normalized strong-coupling
state of the genuine smooth variational core. No eigenstate is assumed. -/
theorem strong_form_fluctuation (M : LocalModel n r k) (κ J b : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J)
    (f : FullState n) (hm : fullMass f = 1)
    (hb : fullEnergy M κ J f ≤ fullBottom M κ J+b) :
    κ*fluctMass f ≤ 3*Real.pi^2*(b+J*(k:ℝ)) := by
  have h1 := mul_le_mul_of_nonneg_left (fluctMass_le_kinetic f) hκ.le
  have h2 := mul_le_mul_of_nonneg_left (strong_form_low_energy M κ J b hκ.le hJ f hm hb)
    (by positivity : 0 ≤ 3*Real.pi^2)
  nlinarith


/-- Cauchy's inequality for two actual continuous wavefunctions on a compact
probability space, obtained from the integrated nonnegative square. -/
private theorem integral_cauchy_sq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (f g : X → ℝ) (hf : Continuous f) (hg : Continuous g) :
    (∫ x, f x*g x ∂μ)^2 ≤ (∫ x, f x^2 ∂μ)*(∫ x, g x^2 ∂μ) := by
  let A := ∫ x, f x^2 ∂μ
  let B := ∫ x, g x^2 ∂μ
  let C := ∫ x, f x*g x ∂μ
  have hquad (z : ℝ) : 0 ≤ A*(z*z)+2*C*z+B := by
    have hh := integral_nonneg (μ := μ) (f := fun x => (z*f x+g x)^2) fun _ => sq_nonneg _
    have hfun : (fun x => (z*f x+g x)^2) =
      fun x => (z*z)*f x^2+(2*z)*(f x*g x)+g x^2 := by funext x; ring
    rw [hfun, integral_add (f := fun x => (z*z)*f x^2+(2*z)*(f x*g x)) (g := fun x => g x^2)
      (((cont_integrable (hf.pow 2)).const_mul _).add ((cont_integrable (hf.mul hg)).const_mul _))
      (cont_integrable (hg.pow 2)),
      integral_add (f := fun x => (z*z)*f x^2) (g := fun x => (2*z)*(f x*g x))
        ((cont_integrable (hf.pow 2)).const_mul _) ((cont_integrable (hf.mul hg)).const_mul _),
      integral_const_mul,integral_const_mul] at hh
    dsimp [A,B,C]
    nlinarith
  have h := discrim_le_zero hquad
  unfold discrim at h
  change C^2≤A*B
  nlinarith

/-- All bounded actual local observables differ from their constant-link
contribution by a bound controlled solely by the genuine selected-link
fluctuation norm, with no product-state or spectral assumption. -/
theorem observable_difference_sq (f : FullState n) (w : SU2×RestCfg n → ℝ)
    (hw : Continuous w) (hwb : ∀ z, |w z| ≤ 1) :
    ((∫ z, w z*f.wave z^2 ∂productHaar n) -
      (∫ z, w z*(constantPart f z)^2 ∂productHaar n))^2 ≤
      4*fullMass f*fluctMass f := by
  let G (z : SU2×RestCfg n) := w z*(f.wave z-constantPart f z)
  let H (z : SU2×RestCfg n) := f.wave z+constantPart f z
  have hG : Continuous G := hw.mul (f.cont.sub (constantPart_cont f))
  have hH : Continuous H := f.cont.add (constantPart_cont f)
  have hc := integral_cauchy_sq (μ := productHaar n) G H hG hH
  have hG2 : (∫ z, G z^2 ∂productHaar n) ≤ fluctMass f := by
    apply integral_mono (cont_integrable (hG.pow 2))
      (cont_integrable ((f.cont.sub (constantPart_cont f)).pow 2))
    intro z
    have h := abs_le.mp (hwb z)
    have hsq : w z^2 ≤ 1 := by nlinarith
    change (w z*(f.wave z-constantPart f z))^2 ≤ (f.wave z-constantPart f z)^2
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg (f.wave z-constantPart f z))]
  have hH2 : (∫ z, H z^2 ∂productHaar n) ≤ 4*fullMass f := by
    have hpt (z : SU2×RestCfg n) : H z^2 ≤ 2*(f.wave z^2+(constantPart f z)^2) := by
      unfold H; nlinarith [sq_nonneg (f.wave z-constantPart f z)]
    have hh := integral_mono (cont_integrable (μ := productHaar n) (hH.pow 2))
      (cont_integrable (μ := productHaar n) (continuous_const.mul ((f.cont.pow 2).add ((constantPart_cont f).pow 2)))) hpt
    change (∫ z, H z^2 ∂productHaar n) ≤ ∫ z, 2*(f.wave z^2+(constantPart f z)^2) ∂productHaar n at hh
    rw [integral_const_mul, integral_add (f := fun z => f.wave z^2) (g := fun z => constantPart f z^2)
      (cont_integrable (f.cont.pow 2)) (cont_integrable ((constantPart_cont f).pow 2)),
      ← fullMass_eq_prod,← constantMass] at hh
    linarith [constantMass_le_mass f]
  have hmul := mul_le_mul hG2 hH2 (integral_nonneg fun z => sq_nonneg (H z))
    (fluctMass_nonneg f)
  have heq : (fun z => G z*H z) =
      fun z => w z*f.wave z^2-w z*(constantPart f z)^2 := by
    funext z; unfold G H; ring
  rw [heq, integral_sub (f := fun z => w z*f.wave z^2) (g := fun z => w z*(constantPart f z)^2)
    (cont_integrable (hw.mul (f.cont.pow 2))) (cont_integrable (hw.mul ((constantPart_cont f).pow 2)))] at hc
  nlinarith

/-- One actual incident Wilson plaquette as an observable on all link factors. -/
def observedTrace (M : LocalModel n r k) (p : Fin k) (z : SU2×RestCfg n) : ℝ :=
  stapleTrace (M.stapleHol p z.2) z.1

theorem observedTrace_cont (M : LocalModel n r k) (p : Fin k) :
    Continuous (observedTrace M p) :=
  SU2.continuous_normTrace.comp (((M.continuous_stapleHol p).comp continuous_snd).mul continuous_fst)

theorem observedTrace_abs (M : LocalModel n r k) (p : Fin k) (z : SU2×RestCfg n) :
    |observedTrace M p z|≤1 := SU2.abs_normTrace_le_one _

def plaquetteMean (M : LocalModel n r k) (p : Fin k) (f : FullState n) : ℝ :=
  ∫ z, observedTrace M p z * f.wave z^2 ∂productHaar n

def plaquetteSquare (M : LocalModel n r k) (p : Fin k) (f : FullState n) : ℝ :=
  ∫ z, observedTrace M p z^2 * f.wave z^2 ∂productHaar n

theorem observedTrace_const_zero (M : LocalModel n r k) (p : Fin k) (f : FullState n) :
    ∫ z, observedTrace M p z*constantPart f z^2 ∂productHaar n = 0 := by
  unfold productHaar
  rw [integral_prod_symm (fun z : SU2×RestCfg n => observedTrace M p z*constantPart f z^2)
    (cont_integrable ((observedTrace_cont M p).mul ((constantPart_cont f).pow 2)))]
  simp_rw [observedTrace,constantPart,integral_mul_const,stapleTrace_mean,zero_mul]
  simp

theorem observedTrace_const_square (M : LocalModel n r k) (p : Fin k) (f : FullState n) :
    ∫ z, observedTrace M p z^2*constantPart f z^2 ∂productHaar n =
      (1/4:ℝ)*constantMass f := by
  unfold productHaar
  rw [integral_prod_symm (fun z : SU2×RestCfg n => observedTrace M p z^2*constantPart f z^2)
    (cont_integrable (((observedTrace_cont M p).pow 2).mul ((constantPart_cont f).pow 2)))]
  simp_rw [observedTrace,constantPart,integral_mul_const,stapleTrace_sq_mean,integral_const_mul]
  rw [constantMass_eq_outer]

theorem plaquetteMean_sq_bound (M : LocalModel n r k) (p : Fin k) (f : FullState n) :
    plaquetteMean M p f ^ 2 ≤ 4*fullMass f*fluctMass f := by
  have hh := observable_difference_sq f (observedTrace M p) (observedTrace_cont M p) (observedTrace_abs M p)
  rw [observedTrace_const_zero, sub_zero] at hh
  exact hh

theorem plaquetteSquare_difference_sq (M : LocalModel n r k) (p : Fin k) (f : FullState n) :
    (plaquetteSquare M p f-(1/4:ℝ)*constantMass f)^2 ≤ 4*fullMass f*fluctMass f := by
  have hwb (z : SU2×RestCfg n) : |observedTrace M p z^2|≤1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have h := abs_le.mp (observedTrace_abs M p z)
    nlinarith
  have hh := observable_difference_sq f (fun z => observedTrace M p z^2)
    ((observedTrace_cont M p).pow 2) hwb
  rw [observedTrace_const_square] at hh
  exact hh

/-- An actual nontrivial local plaquette fluctuation in every normalized
strong-coupling low-energy form state, with a volume-independent threshold. -/
theorem strong_form_plaquette_variance (M : LocalModel n r k) (p : Fin k)
    (κ J b : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J)
    (f : FullState n) (hm : fullMass f=1)
    (hb : fullEnergy M κ J f ≤ fullBottom M κ J+b)
    (hsmall : 3*Real.pi^2*(b+J*(k:ℝ)) ≤ κ/4096) :
    1/8 ≤ plaquetteSquare M p f-(plaquetteMean M p f)^2 := by
  have hF := strong_form_fluctuation M κ J b hκ hJ f hm hb
  have hsmall' : fluctMass f ≤ 1/4096 := by
    apply le_of_mul_le_mul_left _ hκ
    nlinarith only [hF,hsmall]
  have hmu := plaquetteMean_sq_bound M p f
  have hs := plaquetteSquare_difference_sq M p f
  rw [hm] at hmu hs
  have hv := variance_expand f
  rw [hm] at hv
  have hS : plaquetteSquare M p f ≥ (1/4:ℝ)*constantMass f-1/32 := by
    by_contra hn
    have h1 : 0 < (1/4:ℝ)*constantMass f-plaquetteSquare M p f-1/32 := by linarith
    have h2 : 0 < (1/4:ℝ)*constantMass f-plaquetteSquare M p f+1/32 := by linarith
    have hh := mul_pos h1 h2
    nlinarith
  nlinarith



/-- Scalar multiplication of the actual smooth form domain. -/
def scaleState (c : ℝ) (f : FullState n) : FullState n where
  wave := fun z => c*f.wave z
  linkGrad := fun i z => c*f.linkGrad i z
  restGrad := fun e i z => c*f.restGrad e i z
  cont := continuous_const.mul f.cont
  link_cont := fun i => continuous_const.mul (f.link_cont i)
  rest_cont := fun e i => continuous_const.mul (f.rest_cont e i)
  link_deriv := fun i u x => (f.link_deriv i u x).const_mul c
  rest_deriv := fun e i u x => (f.rest_deriv e i u x).const_mul c

theorem scaleState_mass (c : ℝ) (f : FullState n) :
    fullMass (scaleState c f)=c^2*fullMass f := by
  simp_rw [fullMass_eq_prod,scaleState,mul_pow,integral_const_mul]

theorem scaleState_linkK (c : ℝ) (f : FullState n) :
    fullLinkK (scaleState c f)=c^2*fullLinkK f := by
  simp_rw [fullLinkK_eq_prod,scaleState,mul_pow,← Finset.mul_sum,integral_const_mul]

theorem scaleState_energy (M : LocalModel n r k) (κ J c : ℝ) (f : FullState n) :
    fullEnergy M κ J (scaleState c f)=c^2*fullEnergy M κ J f := by
  have he (u : SU2) :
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
theorem exists_normalized_near_bottom (M : LocalModel n r k) (κ J b : ℝ)
    (hb : 0 < b) :
    ∃ f : FullState n, fullMass f=1 ∧ fullEnergy M κ J f < fullBottom M κ J+b := by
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

/-- At sufficiently strong coupling (the threshold depends only on the incident
plaquette count, not the environment size), true normalized near-minimizers
of the actual real Hamiltonian form have strictly positive plaquette variance.
This is a variational non-vacuum fluctuation certificate, not a spectral-window
existence theorem for an unbuilt selfadjoint operator. -/
theorem exists_strong_form_plaquette_fluctuation (M : LocalModel n r k) (p : Fin k)
    (κ J : ℝ) (hκ : 0 < κ) (hJ : 0 < J)
    (hsmall : 3*Real.pi^2*(J+J*(k:ℝ)) ≤ κ/4096) :
    ∃ f : FullState n, fullMass f=1 ∧
      fullEnergy M κ J f < fullBottom M κ J+J ∧
      1/8 ≤ plaquetteSquare M p f-(plaquetteMean M p f)^2 := by
  obtain ⟨f,hm,hb⟩ := exists_normalized_near_bottom M κ J J hJ
  exact ⟨f,hm,hb,strong_form_plaquette_variance M p κ J J hκ hJ.le f hm hb.le hsmall⟩

end YMMassGap.QuantumRigidity.SU2StrongFormConsequences
