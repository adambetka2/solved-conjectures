module

public import MassGap.QuantumRigidity.SUNLie

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open MeasureTheory Set Real Topology
open YMMassGap.SUNRigidity

namespace YMMassGap.QuantumRigidity.SUNHamiltonianForm

variable {N : ℕ} [Fact (2 ≤ N)]

abbrev Axis (N : ℕ) := Fin (Module.finrank ℝ (sunLieAlgebra N))

def axisPath (N : ℕ) (i : Axis N) (t : ℝ) : SUN N :=
  lieFlow (sunLieBasis N i) t

theorem normTrace_abs (U : SUN N) : |normTrace U| ≤ 1 :=
  abs_normTrace_le_one (by have h : 2 ≤ N := Fact.out; omega) U

theorem normTrace_mul_comm (a b : SUN N) : normTrace (a*b) = normTrace (b*a) := by
  unfold normTrace
  change (a.val * b.val).trace.re / _ = (b.val * a.val).trace.re / _
  rw [Matrix.trace_mul_comm]

theorem normTrace_inv (a : SUN N) : normTrace a⁻¹ = normTrace a := by
  unfold normTrace
  change (a.valᴴ).trace.re / _ = a.val.trace.re / _
  rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

/-- The selected link is separated from the finite product of the other actual SU(N) links. -/
abbrev RestCfg (N n : ℕ) := Fin n → SUN N

def restHaar (N n : ℕ) : Measure (RestCfg N n) := Measure.pi (fun _ => (sunHaar N))

instance (N n : ℕ) : IsProbabilityMeasure (restHaar N n) := by
  unfold restHaar
  infer_instance

/-- Oriented link in a Wilson plaquette. -/
structure SignedLink (n : ℕ) where
  link : Fin n
  inverse : Bool

def SignedLink.eval {n : ℕ} (a : SignedLink n) (x : RestCfg N n) : SUN N :=
  if a.inverse then (x a.link)⁻¹ else x a.link

theorem SignedLink.continuous_eval {n : ℕ} (a : SignedLink n) : Continuous (a.eval (N := N)) := by
  unfold SignedLink.eval
  split_ifs
  · exact (continuous_apply _).inv
  · exact continuous_apply _

/-- Nonincident four-link plaquettes and the three remaining factors of each
incident plaquette. An incident trace is cyclically written as tr(staple*u);
an inverse occurrence can first be inverted and cyclically permuted. -/
structure LocalModel (N n r k : ℕ) where
  rest : Fin r → Fin 4 → SignedLink n
  staple : Fin k → Fin 3 → SignedLink n

variable {n r k : ℕ}

def LocalModel.restHol (M : LocalModel N n r k) (p : Fin r) (x : RestCfg N n) : SUN N :=
  (M.rest p 0).eval x * (M.rest p 1).eval x * (M.rest p 2).eval x * (M.rest p 3).eval x

def LocalModel.stapleHol (M : LocalModel N n r k) (p : Fin k) (x : RestCfg N n) : SUN N :=
  (M.staple p 0).eval x * (M.staple p 1).eval x * (M.staple p 2).eval x

def LocalModel.restPotential (M : LocalModel N n r k) (x : RestCfg N n) : ℝ :=
  ∑ p, (1-normTrace (M.restHol p x))

def LocalModel.incPotential (M : LocalModel N n r k) (u : SUN N) (x : RestCfg N n) : ℝ :=
  ∑ p, (1-normTrace (M.stapleHol p x*u))

theorem LocalModel.continuous_restHol (M : LocalModel N n r k) (p : Fin r) :
    Continuous (M.restHol p) :=
  ((((M.rest p 0).continuous_eval (N := N)).mul ((M.rest p 1).continuous_eval (N := N))).mul
    ((M.rest p 2).continuous_eval (N := N))).mul ((M.rest p 3).continuous_eval (N := N))

theorem LocalModel.continuous_stapleHol (M : LocalModel N n r k) (p : Fin k) :
    Continuous (M.stapleHol p) :=
  (((M.staple p 0).continuous_eval (N := N)).mul ((M.staple p 1).continuous_eval (N := N))).mul
    ((M.staple p 2).continuous_eval (N := N))

theorem LocalModel.continuous_restPotential (M : LocalModel N n r k) : Continuous M.restPotential := by
  unfold LocalModel.restPotential
  exact continuous_finsetSum _ fun p _ =>
    continuous_const.sub (continuous_normTrace.comp (M.continuous_restHol p))

theorem LocalModel.continuous_incPotential (M : LocalModel N n r k) :
    Continuous (fun z : SUN N × RestCfg N n => M.incPotential z.1 z.2) := by
  unfold LocalModel.incPotential
  exact continuous_finsetSum _ fun p _ =>
    continuous_const.sub (continuous_normTrace.comp
      (((M.continuous_stapleHol p).comp continuous_snd).mul continuous_fst))

theorem LocalModel.restPotential_nonneg (M : LocalModel N n r k) (x : RestCfg N n) :
    0 ≤ M.restPotential x := by
  unfold LocalModel.restPotential
  apply Finset.sum_nonneg
  intro p hp
  linarith [(abs_le.mp (normTrace_abs (M.restHol p x))).2]

theorem LocalModel.incPotential_nonneg (M : LocalModel N n r k) (u : SUN N) (x : RestCfg N n) :
    0 ≤ M.incPotential u x := by
  unfold LocalModel.incPotential
  apply Finset.sum_nonneg
  intro p hp
  linarith [(abs_le.mp (normTrace_abs (M.stapleHol p x*u))).2]

/-- Every distinct incident plaquette has zero trace mean over its true Haar link. -/
theorem LocalModel.incPotential_average (M : LocalModel N n r k) (x : RestCfg N n) :
    ∫ u : SUN N, M.incPotential u x ∂(sunHaar N) = (k:ℝ) := by
  unfold LocalModel.incPotential
  rw [integral_finsetSum]
  · have h (p : Fin k) : ∫ u : SUN N, (1-normTrace (M.stapleHol p x*u)) ∂(sunHaar N) = 1 := by
      have hh := integral_mul_left_eq_self (μ := sunHaar N) normTrace (M.stapleHol p x)
      rw [integral_sub (f := fun _ : SUN N => (1:ℝ))
        (g := fun u : SUN N => normTrace (M.stapleHol p x*u))
        (integrable_const 1)
        ((continuous_normTrace.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)), hh, trace_mean_zero (Fact.out : 2 ≤ N)]
      simp [integral_const, probReal_univ]
    simp_rw [h]
    simp
  · intro p hp
    exact (continuous_const.sub (continuous_normTrace.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

def restRotate (e : Fin n) (i : Axis N) (t : ℝ) (x : RestCfg N n) : RestCfg N n :=
  Function.update x e (axisPath N i t*x e)

/-- Smooth real form core; derivative witnesses are actual left derivatives,
not an assumed coercivity or ground-state property. -/
structure RestState (N n : ℕ) where
  wave : RestCfg N n → ℝ
  grad : Fin n → Axis N → RestCfg N n → ℝ
  cont : Continuous wave
  grad_cont : ∀ e i, Continuous (grad e i)
  deriv_eq : ∀ e i x, HasDerivAt (fun t : ℝ => wave (restRotate e i t x)) (grad e i x) 0

structure FullState (N n : ℕ) where
  wave : SUN N × RestCfg N n → ℝ
  linkGrad : Axis N → SUN N × RestCfg N n → ℝ
  restGrad : Fin n → Axis N → SUN N × RestCfg N n → ℝ
  cont : Continuous wave
  link_cont : ∀ i, Continuous (linkGrad i)
  rest_cont : ∀ e i, Continuous (restGrad e i)
  link_deriv : ∀ i u x, HasDerivAt (fun t : ℝ => wave (axisPath N i t*u,x)) (linkGrad i (u,x)) 0
  rest_deriv : ∀ e i u x, HasDerivAt (fun t : ℝ => wave (u,restRotate e i t x)) (restGrad e i (u,x)) 0

def FullState.slice (f : FullState N n) (u : SUN N) : RestState N n where
  wave := fun x => f.wave (u,x)
  grad := fun e i x => f.restGrad e i (u,x)
  cont := f.cont.comp (continuous_const.prodMk continuous_id)
  grad_cont := fun e i => (f.rest_cont e i).comp (continuous_const.prodMk continuous_id)
  deriv_eq := fun e i x => f.rest_deriv e i u x

def RestState.constant (N n : ℕ) : RestState N n where
  wave := fun _ => 1
  grad := fun _ _ _ => 0
  cont := continuous_const
  grad_cont := fun _ _ => continuous_const
  deriv_eq := fun _ _ _ => hasDerivAt_const _ _

/-- Exactly the vacuum of the selected bare electric link, tensored with a
genuine smooth state of all other links. -/
def FullState.constantLink (φ : RestState N n) : FullState N n where
  wave := fun z => φ.wave z.2
  linkGrad := fun _ _ => 0
  restGrad := fun e i z => φ.grad e i z.2
  cont := φ.cont.comp continuous_snd
  link_cont := fun _ => continuous_const
  rest_cont := fun e i => (φ.grad_cont e i).comp continuous_snd
  link_deriv := fun _ _ x => hasDerivAt_const _ (φ.wave x)
  rest_deriv := fun e i _ x => φ.deriv_eq e i x

def restMass (φ : RestState N n) : ℝ :=
  ∫ x, φ.wave x^2 ∂restHaar N n

def restDensity (M : LocalModel N n r k) (κ J : ℝ) (φ : RestState N n) (x : RestCfg N n) : ℝ :=
  κ*(∑ e : Fin n, ∑ i : Axis N, (φ.grad e i x)^2) + J*M.restPotential x*φ.wave x^2

def frozenDensity (M : LocalModel N n r k) (κ J : ℝ) (u : SUN N) (φ : RestState N n) (x : RestCfg N n) : ℝ :=
  restDensity M κ J φ x + J*M.incPotential u x*φ.wave x^2

def restEnergy (M : LocalModel N n r k) (κ J : ℝ) (φ : RestState N n) : ℝ :=
  ∫ x, restDensity M κ J φ x ∂restHaar N n

def frozenEnergy (M : LocalModel N n r k) (κ J : ℝ) (u : SUN N) (φ : RestState N n) : ℝ :=
  ∫ x, frozenDensity M κ J u φ x ∂restHaar N n

def fullMass (f : FullState N n) : ℝ :=
  ∫ u : SUN N, restMass (f.slice u) ∂(sunHaar N)

def fullLinkK (f : FullState N n) : ℝ :=
  ∫ u : SUN N, ∫ x, ∑ i : Axis N, (f.linkGrad i (u,x))^2 ∂restHaar N n ∂(sunHaar N)

/-- Actual positive-shifted Wilson magnetic Hamiltonian quadratic form,
written as iterated Haar integration over the selected link and its complement. -/
def fullEnergy (M : LocalModel N n r k) (κ J : ℝ) (f : FullState N n) : ℝ :=
  κ*fullLinkK f + ∫ u : SUN N, frozenEnergy M κ J u (f.slice u) ∂(sunHaar N)

private theorem cont_integrable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {F : X → ℝ} (hF : Continuous F) :
    Integrable F μ := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem restDensity_cont (M : LocalModel N n r k) (κ J : ℝ) (φ : RestState N n) :
    Continuous (restDensity M κ J φ) := by
  unfold restDensity
  exact (continuous_const.mul (continuous_finsetSum _ fun e _ =>
    continuous_finsetSum _ fun i _ => (φ.grad_cont e i).pow 2)).add
    ((continuous_const.mul M.continuous_restPotential).mul (φ.cont.pow 2))

theorem frozenDensity_cont (M : LocalModel N n r k) (κ J : ℝ) (u : SUN N) (φ : RestState N n) :
    Continuous (frozenDensity M κ J u φ) := by
  unfold frozenDensity
  exact (restDensity_cont M κ J φ).add
    ((continuous_const.mul (M.continuous_incPotential.comp (continuous_const.prodMk continuous_id))).mul
      (φ.cont.pow 2))

private theorem full_joint_density_cont (M : LocalModel N n r k) (κ J : ℝ) (f : FullState N n) :
    Continuous (fun z : SUN N × RestCfg N n => frozenDensity M κ J z.1 (f.slice z.1) z.2) := by
  unfold frozenDensity restDensity FullState.slice
  exact ((continuous_const.mul (continuous_finsetSum _ fun e _ =>
    continuous_finsetSum _ fun i _ => (f.rest_cont e i).pow 2)).add
      ((continuous_const.mul (M.continuous_restPotential.comp continuous_snd)).mul (f.cont.pow 2))).add
      ((continuous_const.mul M.continuous_incPotential).mul (f.cont.pow 2))

theorem restMass_nonneg (φ : RestState N n) : 0 ≤ restMass φ :=
  integral_nonneg fun _ => sq_nonneg _

theorem fullMass_nonneg (f : FullState N n) : 0 ≤ fullMass f :=
  integral_nonneg fun u => restMass_nonneg (f.slice u)

theorem fullLinkK_nonneg (f : FullState N n) : 0 ≤ fullLinkK f :=
  integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem restMass_constant : restMass (RestState.constant N n) = 1 := by
  simp [restMass, RestState.constant, integral_const, probReal_univ]

theorem restDensity_nonneg (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (φ : RestState N n) (x : RestCfg N n) : 0 ≤ restDensity M κ J φ x := by
  unfold restDensity
  exact add_nonneg (mul_nonneg hκ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (mul_nonneg (mul_nonneg hJ (M.restPotential_nonneg x)) (sq_nonneg _))

theorem restEnergy_nonneg (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (φ : RestState N n) : 0 ≤ restEnergy M κ J φ :=
  integral_nonneg (restDensity_nonneg M κ J hκ hJ φ)

theorem frozenEnergy_nonneg (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (u : SUN N) (φ : RestState N n) : 0 ≤ frozenEnergy M κ J u φ := by
  apply integral_nonneg
  intro x
  exact add_nonneg (restDensity_nonneg M κ J hκ hJ φ x)
    (mul_nonneg (mul_nonneg hJ (M.incPotential_nonneg u x)) (sq_nonneg _))

theorem fullEnergy_nonneg (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (f : FullState N n) : 0 ≤ fullEnergy M κ J f := by
  exact add_nonneg (mul_nonneg hκ (fullLinkK_nonneg f))
    (integral_nonneg fun u => frozenEnergy_nonneg M κ J hκ hJ u (f.slice u))

def restRayleigh (M : LocalModel N n r k) (κ J : ℝ) : Set ℝ :=
  {v | ∃ φ : RestState N n, 0 < restMass φ ∧ v = restEnergy M κ J φ / restMass φ}

def frozenRayleigh (M : LocalModel N n r k) (κ J : ℝ) : Set ℝ :=
  {v | ∃ (u : SUN N) (φ : RestState N n), 0 < restMass φ ∧ v = frozenEnergy M κ J u φ / restMass φ}

def fullRayleigh (M : LocalModel N n r k) (κ J : ℝ) : Set ℝ :=
  {v | ∃ f : FullState N n, 0 < fullMass f ∧ v = fullEnergy M κ J f / fullMass f}

def restBottom (M : LocalModel N n r k) (κ J : ℝ) : ℝ := sInf (restRayleigh M κ J)
def frozenBottom (M : LocalModel N n r k) (κ J : ℝ) : ℝ := sInf (frozenRayleigh M κ J)
def fullBottom (M : LocalModel N n r k) (κ J : ℝ) : ℝ := sInf (fullRayleigh M κ J)

theorem fullMass_constantLink (φ : RestState N n) :
    fullMass (FullState.constantLink φ) = restMass φ := by
  simp [fullMass, restMass, FullState.constantLink, FullState.slice, integral_const, probReal_univ]

theorem fullLinkK_constantLink (φ : RestState N n) :
    fullLinkK (FullState.constantLink φ) = 0 := by
  simp [fullLinkK, FullState.constantLink]

theorem restRayleigh_nonempty (M : LocalModel N n r k) (κ J : ℝ) :
    (restRayleigh M κ J).Nonempty :=
  ⟨_, RestState.constant N n, by rw [restMass_constant]; norm_num, rfl⟩

theorem frozenRayleigh_nonempty (M : LocalModel N n r k) (κ J : ℝ) :
    (frozenRayleigh M κ J).Nonempty :=
  ⟨_, 1, RestState.constant N n, by rw [restMass_constant]; norm_num, rfl⟩

theorem fullRayleigh_nonempty (M : LocalModel N n r k) (κ J : ℝ) :
    (fullRayleigh M κ J).Nonempty :=
  ⟨_, FullState.constantLink (RestState.constant N n),
    by rw [fullMass_constantLink, restMass_constant]; norm_num, rfl⟩

theorem restRayleigh_bdd (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J) :
    BddBelow (restRayleigh M κ J) := by
  use 0
  rintro v ⟨φ,hφ,rfl⟩
  exact div_nonneg (restEnergy_nonneg M κ J hκ hJ φ) hφ.le

theorem frozenRayleigh_bdd (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J) :
    BddBelow (frozenRayleigh M κ J) := by
  use 0
  rintro v ⟨u,φ,hφ,rfl⟩
  exact div_nonneg (frozenEnergy_nonneg M κ J hκ hJ u φ) hφ.le

theorem fullRayleigh_bdd (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J) :
    BddBelow (fullRayleigh M κ J) := by
  use 0
  rintro v ⟨f,hf,rfl⟩
  exact div_nonneg (fullEnergy_nonneg M κ J hκ hJ f) hf.le

theorem restEnergy_ge_bottom (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (φ : RestState N n) : restBottom M κ J * restMass φ ≤ restEnergy M κ J φ := by
  by_cases h : 0 < restMass φ
  · apply (le_div_iff₀ h).mp
    exact csInf_le (restRayleigh_bdd M κ J hκ hJ) ⟨φ,h,rfl⟩
  · have he : restMass φ = 0 := le_antisymm (le_of_not_gt h) (restMass_nonneg φ)
    rw [he,mul_zero]
    exact restEnergy_nonneg M κ J hκ hJ φ

theorem frozenEnergy_ge_bottom (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (u : SUN N) (φ : RestState N n) :
    frozenBottom M κ J * restMass φ ≤ frozenEnergy M κ J u φ := by
  by_cases h : 0 < restMass φ
  · apply (le_div_iff₀ h).mp
    exact csInf_le (frozenRayleigh_bdd M κ J hκ hJ) ⟨u,φ,h,rfl⟩
  · have he : restMass φ = 0 := le_antisymm (le_of_not_gt h) (restMass_nonneg φ)
    rw [he,mul_zero]
    exact frozenEnergy_nonneg M κ J hκ hJ u φ

theorem restEnergy_le_frozen (M : LocalModel N n r k) (κ J : ℝ) (hJ : 0 ≤ J)
    (u : SUN N) (φ : RestState N n) : restEnergy M κ J φ ≤ frozenEnergy M κ J u φ := by
  apply integral_mono (cont_integrable (restDensity_cont M κ J φ)) (cont_integrable (frozenDensity_cont M κ J u φ))
  intro x
  unfold frozenDensity
  have h := mul_nonneg (mul_nonneg hJ (M.incPotential_nonneg u x)) (sq_nonneg (φ.wave x))
  linarith

private theorem fullMass_integrable (f : FullState N n) :
    Integrable (fun u : SUN N => restMass (f.slice u)) (sunHaar N) :=
  (cont_integrable (μ := (sunHaar N).prod (restHaar N n)) (f.cont.pow 2)).integral_prod_left

private theorem frozenEnergy_integrable (M : LocalModel N n r k) (κ J : ℝ) (f : FullState N n) :
    Integrable (fun u : SUN N => frozenEnergy M κ J u (f.slice u)) (sunHaar N) :=
  (cont_integrable (μ := (sunHaar N).prod (restHaar N n)) (full_joint_density_cont M κ J f)).integral_prod_left

/-- Lower comparison through actual integrated frozen fibres. -/
theorem fullEnergy_ge_frozen (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (f : FullState N n) : κ*fullLinkK f + frozenBottom M κ J*fullMass f ≤ fullEnergy M κ J f := by
  have h := integral_mono ((fullMass_integrable f).const_mul (frozenBottom M κ J))
    (frozenEnergy_integrable M κ J f)
    (fun u => frozenEnergy_ge_bottom M κ J hκ hJ u (f.slice u))
  rw [integral_const_mul] at h
  unfold fullEnergy fullMass
  linarith

/-- Strong-coupling lower comparison dropping only the nonnegative incident
magnetic terms. The bottom is defined by the actual remaining-link Rayleigh form. -/
theorem fullEnergy_ge_rest (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (f : FullState N n) : κ*fullLinkK f + restBottom M κ J*fullMass f ≤ fullEnergy M κ J f := by
  have h := integral_mono ((fullMass_integrable f).const_mul (restBottom M κ J))
    (frozenEnergy_integrable M κ J f)
    (fun u => (restEnergy_ge_bottom M κ J hκ hJ (f.slice u)).trans
      (restEnergy_le_frozen M κ J hJ u (f.slice u)))
  rw [integral_const_mul] at h
  unfold fullEnergy fullMass
  linarith

theorem constantLink_energy (M : LocalModel N n r k) (κ J : ℝ) (φ : RestState N n) :
    fullEnergy M κ J (FullState.constantLink φ) =
      restEnergy M κ J φ + J*(k:ℝ)*restMass φ := by
  have hslice (u : SUN N) : (FullState.constantLink φ).slice u = φ := by
    cases φ; rfl
  have hfrozen (u : SUN N) : frozenEnergy M κ J u φ =
      restEnergy M κ J φ + J*(∫ x, M.incPotential u x*φ.wave x^2 ∂restHaar N n) := by
    unfold frozenEnergy frozenDensity restEnergy
    have hfun : (fun x => restDensity M κ J φ x + J*M.incPotential u x*φ.wave x^2) =
      fun x => restDensity M κ J φ x + J*(M.incPotential u x*φ.wave x^2) := by funext x; ring
    rw [hfun, integral_add (f := restDensity M κ J φ) (g := fun x => J*(M.incPotential u x*φ.wave x^2))
      (cont_integrable (restDensity_cont M κ J φ))
      (cont_integrable (continuous_const.mul
        ((M.continuous_incPotential.comp (continuous_const.prodMk continuous_id)).mul (φ.cont.pow 2)))) ,
      integral_const_mul]
    -- The multiplication in the actual density is left-associated.
  have hi : Integrable (fun z : SUN N × RestCfg N n => M.incPotential z.1 z.2*φ.wave z.2^2)
      ((sunHaar N).prod (restHaar N n)) :=
    cont_integrable (M.continuous_incPotential.mul ((φ.cont.comp continuous_snd).pow 2))
  unfold fullEnergy
  rw [fullLinkK_constantLink,mul_zero,zero_add]
  simp_rw [hslice,hfrozen]
  rw [integral_add (f := fun _ : SUN N => restEnergy M κ J φ)
    (g := fun u => J*(∫ x, M.incPotential u x*φ.wave x^2 ∂restHaar N n))
    (integrable_const _) (hi.integral_prod_left.const_mul _), integral_const_mul,
    integral_integral_swap hi]
  simp_rw [integral_mul_const,M.incPotential_average,integral_const_mul]
  simp [integral_const,probReal_univ,restMass,mul_assoc]

/-- Actual strong-coupling trial energy gives the upper comparison of infima.
No assumed minimizer, spectrum or positivity of a ground state is used. -/
theorem fullBottom_le_rest (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J) :
    fullBottom M κ J ≤ restBottom M κ J + J*(k:ℝ) := by
  have h : fullBottom M κ J - J*(k:ℝ) ≤ restBottom M κ J := by
    apply le_csInf (restRayleigh_nonempty M κ J)
    rintro v ⟨φ,hφ,rfl⟩
    have hu : fullBottom M κ J ≤ fullEnergy M κ J (FullState.constantLink φ) /
        fullMass (FullState.constantLink φ) :=
      csInf_le (fullRayleigh_bdd M κ J hκ hJ)
        ⟨FullState.constantLink φ, by rwa [fullMass_constantLink], rfl⟩
    rw [constantLink_energy, fullMass_constantLink, add_div, mul_div_cancel_right₀ _ (ne_of_gt hφ)] at hu
    linarith
  linarith

/-- Strong-coupling local electric coercivity on the actual Haar-product
Hamiltonian form core, relative to its independently defined variational bottom. -/
theorem strong_form_relative (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (f : FullState N n) :
    κ*fullLinkK f ≤ fullEnergy M κ J f - fullBottom M κ J*fullMass f + J*(k:ℝ)*fullMass f := by
  have h1 := fullEnergy_ge_rest M κ J hκ hJ f
  have h2 := mul_le_mul_of_nonneg_right (fullBottom_le_rest M κ J hκ hJ) (fullMass_nonneg f)
  nlinarith


theorem strong_form_low_energy (M : LocalModel N n r k) (κ J b : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (f : FullState N n) (hm : fullMass f = 1)
    (hb : fullEnergy M κ J f ≤ fullBottom M κ J + b) :
    κ*fullLinkK f ≤ b + J*(k:ℝ) := by
  have h := strong_form_relative M κ J hκ hJ f
  rw [hm, mul_one, mul_one] at h
  linarith

theorem four_link_trace_slots (u a b c : SUN N) :
    normTrace (u*a*b*c) = normTrace (a*b*c*u) ∧
    normTrace (a*u*b*c) = normTrace (b*c*a*u) ∧
    normTrace (a*b*u*c) = normTrace (c*a*b*u) := by
  constructor
  · rw [show u*a*b*c = u*(a*b*c) by simp [mul_assoc], normTrace_mul_comm]
  constructor
  · rw [show a*u*b*c = (a*u)*(b*c) by simp [mul_assoc], normTrace_mul_comm]
    simp [mul_assoc]
  · rw [normTrace_mul_comm (a*b*u) c]
    simp [mul_assoc]

theorem trace_inverse_slot (u s : SUN N) :
    normTrace (s*u⁻¹) = normTrace (s⁻¹*u) := by
  rw [← normTrace_inv (s*u⁻¹)]
  simp only [mul_inv_rev, inv_inv]
  exact normTrace_mul_comm u s⁻¹

def SignedLink.flip {n : ℕ} (a : SignedLink n) : SignedLink n := ⟨a.link,!a.inverse⟩

theorem SignedLink.flip_eval {n : ℕ} (a : SignedLink n) (x : RestCfg N n) :
    a.flip.eval x = (a.eval x)⁻¹ := by
  cases a with
  | mk e inv =>
    cases inv <;> simp [SignedLink.flip,SignedLink.eval]

/-- Every negative selected slot may use the reversed triple with all three
other orientations flipped: its true trace then has a positive selected link. -/
theorem negative_staple_trace (s : Fin 3 → SignedLink n) (x : RestCfg N n) (u : SUN N) :
    normTrace ((s 0).eval x * (s 1).eval x * (s 2).eval x * u⁻¹) =
      normTrace (((s 2).flip.eval x)*((s 1).flip.eval x)*((s 0).flip.eval x)*u) := by
  rw [trace_inverse_slot]
  simp [SignedLink.flip_eval, mul_inv_rev, mul_assoc]

/-- Complex smooth states are represented by their actual real and imaginary
wavefunctions with genuine left derivative witnesses. -/
structure ComplexFullState (N n : ℕ) where
  re : FullState N n
  im : FullState N n

def ComplexFullState.wave (f : ComplexFullState N n) (z : SUN N × RestCfg N n) : ℂ :=
  (f.re.wave z : ℂ) + (f.im.wave z : ℂ)*Complex.I

def complexMass (f : ComplexFullState N n) : ℝ := fullMass f.re + fullMass f.im

def complexLinkK (f : ComplexFullState N n) : ℝ := fullLinkK f.re + fullLinkK f.im

def complexEnergy (M : LocalModel N n r k) (κ J : ℝ) (f : ComplexFullState N n) : ℝ :=
  fullEnergy M κ J f.re + fullEnergy M κ J f.im

/-- The complex mass is exactly the genuine L² mass in iterated Haar variables. -/
theorem complexMass_eq_integral (f : ComplexFullState N n) :
    complexMass f = ∫ u : SUN N, ∫ x, Complex.normSq (f.wave (u,x)) ∂restHaar N n ∂(sunHaar N) := by
  have hpt (u : SUN N) (x : RestCfg N n) :
      Complex.normSq (f.wave (u,x)) = f.re.wave (u,x)^2 + f.im.wave (u,x)^2 := by
    simp [ComplexFullState.wave, Complex.normSq_apply, pow_two]
  simp_rw [hpt]
  have h1 := fullMass_integrable f.re
  have h2 := fullMass_integrable f.im
  unfold complexMass fullMass
  have heq (u : SUN N) :
      (∫ x, f.re.wave (u,x)^2 + f.im.wave (u,x)^2 ∂restHaar N n) =
        restMass (f.re.slice u)+restMass (f.im.slice u) := by
    unfold restMass FullState.slice
    exact integral_add
      (cont_integrable ((f.re.cont.comp (continuous_const.prodMk continuous_id)).pow 2))
      (cont_integrable ((f.im.cont.comp (continuous_const.prodMk continuous_id)).pow 2))
  simp_rw [heq]
  rw [integral_add h1 h2]

/-- Extension of the actual local form estimate to complex wavefunctions by
the exact real/imaginary splitting of the Dirichlet and magnetic forms. -/
theorem complex_strong_form_relative (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (f : ComplexFullState N n) :
    κ*complexLinkK f ≤ complexEnergy M κ J f-fullBottom M κ J*complexMass f +
      J*(k:ℝ)*complexMass f := by
  have h1 := strong_form_relative M κ J hκ hJ f.re
  have h2 := strong_form_relative M κ J hκ hJ f.im
  unfold complexLinkK complexEnergy complexMass
  nlinarith

/-- The independently defined real and complex Rayleigh bottoms agree, not a
circular identification of a spectral gap. -/
def complexRayleigh (M : LocalModel N n r k) (κ J : ℝ) : Set ℝ :=
  {v | ∃ f : ComplexFullState N n, 0 < complexMass f ∧ v = complexEnergy M κ J f / complexMass f}

def complexBottom (M : LocalModel N n r k) (κ J : ℝ) : ℝ := sInf (complexRayleigh M κ J)

def FullState.zero (N n : ℕ) : FullState N n where
  wave := fun _ => 0
  linkGrad := fun _ _ => 0
  restGrad := fun _ _ _ => 0
  cont := continuous_const
  link_cont := fun _ => continuous_const
  rest_cont := fun _ _ => continuous_const
  link_deriv := fun _ _ _ => hasDerivAt_const _ _
  rest_deriv := fun _ _ _ _ => hasDerivAt_const _ _

theorem fullMass_zero : fullMass (FullState.zero N n) = 0 := by
  simp [fullMass, restMass, FullState.zero, FullState.slice]

theorem fullEnergy_zero (M : LocalModel N n r k) (κ J : ℝ) : fullEnergy M κ J (FullState.zero N n) = 0 := by
  simp [fullEnergy, fullLinkK, frozenEnergy, frozenDensity, restDensity, FullState.zero, FullState.slice]

theorem fullBottom_le_energy (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (f : FullState N n) : fullBottom M κ J * fullMass f ≤ fullEnergy M κ J f := by
  by_cases h : 0 < fullMass f
  · apply (le_div_iff₀ h).mp
    exact csInf_le (fullRayleigh_bdd M κ J hκ hJ) ⟨f,h,rfl⟩
  · have hm : fullMass f = 0 := le_antisymm (le_of_not_gt h) (fullMass_nonneg f)
    rw [hm,mul_zero]
    exact fullEnergy_nonneg M κ J hκ hJ f

theorem complexBottom_eq_real (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J) :
    complexBottom M κ J = fullBottom M κ J := by
  have hne : (complexRayleigh M κ J).Nonempty := by
    refine ⟨_, ⟨FullState.constantLink (RestState.constant N n),FullState.zero N n⟩, ?_, rfl⟩
    simp [complexMass, fullMass_constantLink, restMass_constant, fullMass_zero]
  have hbdd : BddBelow (complexRayleigh M κ J) := by
    use 0
    rintro v ⟨f,hf,rfl⟩
    exact div_nonneg (add_nonneg (fullEnergy_nonneg M κ J hκ hJ f.re)
      (fullEnergy_nonneg M κ J hκ hJ f.im)) hf.le
  apply le_antisymm
  · apply le_csInf (fullRayleigh_nonempty M κ J)
    rintro v ⟨f,hf,rfl⟩
    have hu : complexBottom M κ J ≤ complexEnergy M κ J ⟨f,FullState.zero N n⟩ /
        complexMass ⟨f,FullState.zero N n⟩ :=
      csInf_le hbdd ⟨⟨f,FullState.zero N n⟩, by simpa [complexMass,fullMass_zero] using hf,rfl⟩
    simpa [complexEnergy,complexMass,fullMass_zero,fullEnergy_zero] using hu
  · apply le_csInf hne
    rintro v ⟨f,hf,rfl⟩
    apply (le_div_iff₀ hf).2
    have h1 := fullBottom_le_energy M κ J hκ hJ f.re
    have h2 := fullBottom_le_energy M κ J hκ hJ f.im
    unfold complexMass complexEnergy
    nlinarith

end YMMassGap.QuantumRigidity.SUNHamiltonianForm
