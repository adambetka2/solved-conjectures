module

public import MassGap.QuantumRigidity.SU2ElectricPacket

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped BigOperators
open MeasureTheory Set Real Topology
open YMMassGap.QuantumRigidity.SU2ElectricPacket

namespace YMMassGap.QuantumRigidity.SU2HamiltonianForm

/-- The selected link is separated from the finite product of the other actual SU(2) links. -/
abbrev RestCfg (n : ℕ) := Fin n → SU2

def restHaar (n : ℕ) : Measure (RestCfg n) := Measure.pi (fun _ => su2Haar)

instance (n : ℕ) : IsProbabilityMeasure (restHaar n) := by
  unfold restHaar
  infer_instance

/-- Oriented link in a Wilson plaquette. -/
structure SignedLink (n : ℕ) where
  link : Fin n
  inverse : Bool

def SignedLink.eval {n : ℕ} (a : SignedLink n) (x : RestCfg n) : SU2 :=
  if a.inverse then (x a.link)⁻¹ else x a.link

theorem SignedLink.continuous_eval {n : ℕ} (a : SignedLink n) : Continuous a.eval := by
  unfold SignedLink.eval
  split_ifs
  · exact (continuous_apply _).inv
  · exact continuous_apply _

/-- Nonincident four-link plaquettes and the three remaining factors of each
incident plaquette. An incident trace is cyclically written as tr(staple*u);
an inverse occurrence can first be inverted and cyclically permuted. -/
structure LocalModel (n r k : ℕ) where
  rest : Fin r → Fin 4 → SignedLink n
  staple : Fin k → Fin 3 → SignedLink n

variable {n r k : ℕ}

def LocalModel.restHol (M : LocalModel n r k) (p : Fin r) (x : RestCfg n) : SU2 :=
  (M.rest p 0).eval x * (M.rest p 1).eval x * (M.rest p 2).eval x * (M.rest p 3).eval x

def LocalModel.stapleHol (M : LocalModel n r k) (p : Fin k) (x : RestCfg n) : SU2 :=
  (M.staple p 0).eval x * (M.staple p 1).eval x * (M.staple p 2).eval x

def LocalModel.restPotential (M : LocalModel n r k) (x : RestCfg n) : ℝ :=
  ∑ p, (1-SU2.normTrace (M.restHol p x))

def LocalModel.incPotential (M : LocalModel n r k) (u : SU2) (x : RestCfg n) : ℝ :=
  ∑ p, (1-SU2.normTrace (M.stapleHol p x*u))

theorem LocalModel.continuous_restHol (M : LocalModel n r k) (p : Fin r) :
    Continuous (M.restHol p) :=
  (((M.rest p 0).continuous_eval.mul (M.rest p 1).continuous_eval).mul
    (M.rest p 2).continuous_eval).mul (M.rest p 3).continuous_eval

theorem LocalModel.continuous_stapleHol (M : LocalModel n r k) (p : Fin k) :
    Continuous (M.stapleHol p) :=
  ((M.staple p 0).continuous_eval.mul (M.staple p 1).continuous_eval).mul
    (M.staple p 2).continuous_eval

theorem LocalModel.continuous_restPotential (M : LocalModel n r k) : Continuous M.restPotential := by
  unfold LocalModel.restPotential
  exact continuous_finsetSum _ fun p _ =>
    continuous_const.sub (SU2.continuous_normTrace.comp (M.continuous_restHol p))

theorem LocalModel.continuous_incPotential (M : LocalModel n r k) :
    Continuous (fun z : SU2 × RestCfg n => M.incPotential z.1 z.2) := by
  unfold LocalModel.incPotential
  exact continuous_finsetSum _ fun p _ =>
    continuous_const.sub (SU2.continuous_normTrace.comp
      (((M.continuous_stapleHol p).comp continuous_snd).mul continuous_fst))

theorem LocalModel.restPotential_nonneg (M : LocalModel n r k) (x : RestCfg n) :
    0 ≤ M.restPotential x := by
  unfold LocalModel.restPotential
  apply Finset.sum_nonneg
  intro p hp
  linarith [(abs_le.mp (SU2.abs_normTrace_le_one (M.restHol p x))).2]

theorem LocalModel.incPotential_nonneg (M : LocalModel n r k) (u : SU2) (x : RestCfg n) :
    0 ≤ M.incPotential u x := by
  unfold LocalModel.incPotential
  apply Finset.sum_nonneg
  intro p hp
  linarith [(abs_le.mp (SU2.abs_normTrace_le_one (M.stapleHol p x*u))).2]

/-- Every distinct incident plaquette has zero trace mean over its true Haar link. -/
theorem LocalModel.incPotential_average (M : LocalModel n r k) (x : RestCfg n) :
    ∫ u : SU2, M.incPotential u x ∂su2Haar = (k:ℝ) := by
  unfold LocalModel.incPotential
  rw [integral_finsetSum]
  · have h (p : Fin k) : ∫ u : SU2, (1-SU2.normTrace (M.stapleHol p x*u)) ∂su2Haar = 1 := by
      have hh := integral_su2Haar_mul_left (M.stapleHol p x) SU2.normTrace
      rw [integral_sub (f := fun _ : SU2 => (1:ℝ))
        (g := fun u : SU2 => SU2.normTrace (M.stapleHol p x*u))
        (integrable_const 1)
        ((SU2.continuous_normTrace.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)), hh, integral_su2Haar_normTrace]
      simp [integral_const, probReal_univ]
    simp_rw [h]
    simp
  · intro p hp
    exact (continuous_const.sub (SU2.continuous_normTrace.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

def restRotate (e : Fin n) (i : Fin 3) (t : ℝ) (x : RestCfg n) : RestCfg n :=
  Function.update x e (rotPath i t*x e)

/-- Smooth real form core; derivative witnesses are actual left derivatives,
not an assumed coercivity or ground-state property. -/
structure RestState (n : ℕ) where
  wave : RestCfg n → ℝ
  grad : Fin n → Fin 3 → RestCfg n → ℝ
  cont : Continuous wave
  grad_cont : ∀ e i, Continuous (grad e i)
  deriv_eq : ∀ e i x, HasDerivAt (fun t : ℝ => wave (restRotate e i t x)) (grad e i x) 0

structure FullState (n : ℕ) where
  wave : SU2 × RestCfg n → ℝ
  linkGrad : Fin 3 → SU2 × RestCfg n → ℝ
  restGrad : Fin n → Fin 3 → SU2 × RestCfg n → ℝ
  cont : Continuous wave
  link_cont : ∀ i, Continuous (linkGrad i)
  rest_cont : ∀ e i, Continuous (restGrad e i)
  link_deriv : ∀ i u x, HasDerivAt (fun t : ℝ => wave (rotPath i t*u,x)) (linkGrad i (u,x)) 0
  rest_deriv : ∀ e i u x, HasDerivAt (fun t : ℝ => wave (u,restRotate e i t x)) (restGrad e i (u,x)) 0

def FullState.slice (f : FullState n) (u : SU2) : RestState n where
  wave := fun x => f.wave (u,x)
  grad := fun e i x => f.restGrad e i (u,x)
  cont := f.cont.comp (continuous_const.prodMk continuous_id)
  grad_cont := fun e i => (f.rest_cont e i).comp (continuous_const.prodMk continuous_id)
  deriv_eq := fun e i x => f.rest_deriv e i u x

def RestState.constant (n : ℕ) : RestState n where
  wave := fun _ => 1
  grad := fun _ _ _ => 0
  cont := continuous_const
  grad_cont := fun _ _ => continuous_const
  deriv_eq := fun _ _ _ => hasDerivAt_const _ _

/-- Exactly the vacuum of the selected bare electric link, tensored with a
genuine smooth state of all other links. -/
def FullState.constantLink (φ : RestState n) : FullState n where
  wave := fun z => φ.wave z.2
  linkGrad := fun _ _ => 0
  restGrad := fun e i z => φ.grad e i z.2
  cont := φ.cont.comp continuous_snd
  link_cont := fun _ => continuous_const
  rest_cont := fun e i => (φ.grad_cont e i).comp continuous_snd
  link_deriv := fun _ _ x => hasDerivAt_const _ (φ.wave x)
  rest_deriv := fun e i _ x => φ.deriv_eq e i x

def restMass (φ : RestState n) : ℝ :=
  ∫ x, φ.wave x^2 ∂restHaar n

def restDensity (M : LocalModel n r k) (κ J : ℝ) (φ : RestState n) (x : RestCfg n) : ℝ :=
  κ*(∑ e : Fin n, ∑ i : Fin 3, (φ.grad e i x)^2) + J*M.restPotential x*φ.wave x^2

def frozenDensity (M : LocalModel n r k) (κ J : ℝ) (u : SU2) (φ : RestState n) (x : RestCfg n) : ℝ :=
  restDensity M κ J φ x + J*M.incPotential u x*φ.wave x^2

def restEnergy (M : LocalModel n r k) (κ J : ℝ) (φ : RestState n) : ℝ :=
  ∫ x, restDensity M κ J φ x ∂restHaar n

def frozenEnergy (M : LocalModel n r k) (κ J : ℝ) (u : SU2) (φ : RestState n) : ℝ :=
  ∫ x, frozenDensity M κ J u φ x ∂restHaar n

def fullMass (f : FullState n) : ℝ :=
  ∫ u : SU2, restMass (f.slice u) ∂su2Haar

def fullLinkK (f : FullState n) : ℝ :=
  ∫ u : SU2, ∫ x, ∑ i : Fin 3, (f.linkGrad i (u,x))^2 ∂restHaar n ∂su2Haar

/-- Actual positive-shifted Wilson magnetic Hamiltonian quadratic form,
written as iterated Haar integration over the selected link and its complement. -/
def fullEnergy (M : LocalModel n r k) (κ J : ℝ) (f : FullState n) : ℝ :=
  κ*fullLinkK f + ∫ u : SU2, frozenEnergy M κ J u (f.slice u) ∂su2Haar

private theorem cont_integrable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {F : X → ℝ} (hF : Continuous F) :
    Integrable F μ := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem restDensity_cont (M : LocalModel n r k) (κ J : ℝ) (φ : RestState n) :
    Continuous (restDensity M κ J φ) := by
  unfold restDensity
  exact (continuous_const.mul (continuous_finsetSum _ fun e _ =>
    continuous_finsetSum _ fun i _ => (φ.grad_cont e i).pow 2)).add
    ((continuous_const.mul M.continuous_restPotential).mul (φ.cont.pow 2))

theorem frozenDensity_cont (M : LocalModel n r k) (κ J : ℝ) (u : SU2) (φ : RestState n) :
    Continuous (frozenDensity M κ J u φ) := by
  unfold frozenDensity
  exact (restDensity_cont M κ J φ).add
    ((continuous_const.mul (M.continuous_incPotential.comp (continuous_const.prodMk continuous_id))).mul
      (φ.cont.pow 2))

private theorem full_joint_density_cont (M : LocalModel n r k) (κ J : ℝ) (f : FullState n) :
    Continuous (fun z : SU2 × RestCfg n => frozenDensity M κ J z.1 (f.slice z.1) z.2) := by
  unfold frozenDensity restDensity FullState.slice
  exact ((continuous_const.mul (continuous_finsetSum _ fun e _ =>
    continuous_finsetSum _ fun i _ => (f.rest_cont e i).pow 2)).add
      ((continuous_const.mul (M.continuous_restPotential.comp continuous_snd)).mul (f.cont.pow 2))).add
      ((continuous_const.mul M.continuous_incPotential).mul (f.cont.pow 2))

theorem restMass_nonneg (φ : RestState n) : 0 ≤ restMass φ :=
  integral_nonneg fun _ => sq_nonneg _

theorem fullMass_nonneg (f : FullState n) : 0 ≤ fullMass f :=
  integral_nonneg fun u => restMass_nonneg (f.slice u)

theorem fullLinkK_nonneg (f : FullState n) : 0 ≤ fullLinkK f :=
  integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem restMass_constant : restMass (RestState.constant n) = 1 := by
  simp [restMass, RestState.constant, integral_const, probReal_univ]

theorem restDensity_nonneg (M : LocalModel n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (φ : RestState n) (x : RestCfg n) : 0 ≤ restDensity M κ J φ x := by
  unfold restDensity
  exact add_nonneg (mul_nonneg hκ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (mul_nonneg (mul_nonneg hJ (M.restPotential_nonneg x)) (sq_nonneg _))

theorem restEnergy_nonneg (M : LocalModel n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (φ : RestState n) : 0 ≤ restEnergy M κ J φ :=
  integral_nonneg (restDensity_nonneg M κ J hκ hJ φ)

theorem frozenEnergy_nonneg (M : LocalModel n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (u : SU2) (φ : RestState n) : 0 ≤ frozenEnergy M κ J u φ := by
  apply integral_nonneg
  intro x
  exact add_nonneg (restDensity_nonneg M κ J hκ hJ φ x)
    (mul_nonneg (mul_nonneg hJ (M.incPotential_nonneg u x)) (sq_nonneg _))

theorem fullEnergy_nonneg (M : LocalModel n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (f : FullState n) : 0 ≤ fullEnergy M κ J f := by
  exact add_nonneg (mul_nonneg hκ (fullLinkK_nonneg f))
    (integral_nonneg fun u => frozenEnergy_nonneg M κ J hκ hJ u (f.slice u))

def restRayleigh (M : LocalModel n r k) (κ J : ℝ) : Set ℝ :=
  {v | ∃ φ : RestState n, 0 < restMass φ ∧ v = restEnergy M κ J φ / restMass φ}

def frozenRayleigh (M : LocalModel n r k) (κ J : ℝ) : Set ℝ :=
  {v | ∃ (u : SU2) (φ : RestState n), 0 < restMass φ ∧ v = frozenEnergy M κ J u φ / restMass φ}

def fullRayleigh (M : LocalModel n r k) (κ J : ℝ) : Set ℝ :=
  {v | ∃ f : FullState n, 0 < fullMass f ∧ v = fullEnergy M κ J f / fullMass f}

def restBottom (M : LocalModel n r k) (κ J : ℝ) : ℝ := sInf (restRayleigh M κ J)
def frozenBottom (M : LocalModel n r k) (κ J : ℝ) : ℝ := sInf (frozenRayleigh M κ J)
def fullBottom (M : LocalModel n r k) (κ J : ℝ) : ℝ := sInf (fullRayleigh M κ J)

theorem fullMass_constantLink (φ : RestState n) :
    fullMass (FullState.constantLink φ) = restMass φ := by
  simp [fullMass, restMass, FullState.constantLink, FullState.slice, integral_const, probReal_univ]

theorem fullLinkK_constantLink (φ : RestState n) :
    fullLinkK (FullState.constantLink φ) = 0 := by
  simp [fullLinkK, FullState.constantLink]

theorem restRayleigh_nonempty (M : LocalModel n r k) (κ J : ℝ) :
    (restRayleigh M κ J).Nonempty :=
  ⟨_, RestState.constant n, by rw [restMass_constant]; norm_num, rfl⟩

theorem frozenRayleigh_nonempty (M : LocalModel n r k) (κ J : ℝ) :
    (frozenRayleigh M κ J).Nonempty :=
  ⟨_, 1, RestState.constant n, by rw [restMass_constant]; norm_num, rfl⟩

theorem fullRayleigh_nonempty (M : LocalModel n r k) (κ J : ℝ) :
    (fullRayleigh M κ J).Nonempty :=
  ⟨_, FullState.constantLink (RestState.constant n),
    by rw [fullMass_constantLink, restMass_constant]; norm_num, rfl⟩

theorem restRayleigh_bdd (M : LocalModel n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J) :
    BddBelow (restRayleigh M κ J) := by
  use 0
  rintro v ⟨φ,hφ,rfl⟩
  exact div_nonneg (restEnergy_nonneg M κ J hκ hJ φ) hφ.le

theorem frozenRayleigh_bdd (M : LocalModel n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J) :
    BddBelow (frozenRayleigh M κ J) := by
  use 0
  rintro v ⟨u,φ,hφ,rfl⟩
  exact div_nonneg (frozenEnergy_nonneg M κ J hκ hJ u φ) hφ.le

theorem fullRayleigh_bdd (M : LocalModel n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J) :
    BddBelow (fullRayleigh M κ J) := by
  use 0
  rintro v ⟨f,hf,rfl⟩
  exact div_nonneg (fullEnergy_nonneg M κ J hκ hJ f) hf.le

theorem restEnergy_ge_bottom (M : LocalModel n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (φ : RestState n) : restBottom M κ J * restMass φ ≤ restEnergy M κ J φ := by
  by_cases h : 0 < restMass φ
  · apply (le_div_iff₀ h).mp
    exact csInf_le (restRayleigh_bdd M κ J hκ hJ) ⟨φ,h,rfl⟩
  · have he : restMass φ = 0 := le_antisymm (le_of_not_gt h) (restMass_nonneg φ)
    rw [he,mul_zero]
    exact restEnergy_nonneg M κ J hκ hJ φ

theorem frozenEnergy_ge_bottom (M : LocalModel n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (u : SU2) (φ : RestState n) :
    frozenBottom M κ J * restMass φ ≤ frozenEnergy M κ J u φ := by
  by_cases h : 0 < restMass φ
  · apply (le_div_iff₀ h).mp
    exact csInf_le (frozenRayleigh_bdd M κ J hκ hJ) ⟨u,φ,h,rfl⟩
  · have he : restMass φ = 0 := le_antisymm (le_of_not_gt h) (restMass_nonneg φ)
    rw [he,mul_zero]
    exact frozenEnergy_nonneg M κ J hκ hJ u φ

theorem restEnergy_le_frozen (M : LocalModel n r k) (κ J : ℝ) (hJ : 0 ≤ J)
    (u : SU2) (φ : RestState n) : restEnergy M κ J φ ≤ frozenEnergy M κ J u φ := by
  apply integral_mono (cont_integrable (restDensity_cont M κ J φ)) (cont_integrable (frozenDensity_cont M κ J u φ))
  intro x
  unfold frozenDensity
  have h := mul_nonneg (mul_nonneg hJ (M.incPotential_nonneg u x)) (sq_nonneg (φ.wave x))
  linarith

private theorem fullMass_integrable (f : FullState n) :
    Integrable (fun u : SU2 => restMass (f.slice u)) su2Haar :=
  (cont_integrable (μ := su2Haar.prod (restHaar n)) (f.cont.pow 2)).integral_prod_left

private theorem frozenEnergy_integrable (M : LocalModel n r k) (κ J : ℝ) (f : FullState n) :
    Integrable (fun u : SU2 => frozenEnergy M κ J u (f.slice u)) su2Haar :=
  (cont_integrable (μ := su2Haar.prod (restHaar n)) (full_joint_density_cont M κ J f)).integral_prod_left

/-- Lower comparison through actual integrated frozen fibres. -/
theorem fullEnergy_ge_frozen (M : LocalModel n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (f : FullState n) : κ*fullLinkK f + frozenBottom M κ J*fullMass f ≤ fullEnergy M κ J f := by
  have h := integral_mono ((fullMass_integrable f).const_mul (frozenBottom M κ J))
    (frozenEnergy_integrable M κ J f)
    (fun u => frozenEnergy_ge_bottom M κ J hκ hJ u (f.slice u))
  rw [integral_const_mul] at h
  unfold fullEnergy fullMass
  linarith

/-- Strong-coupling lower comparison dropping only the nonnegative incident
magnetic terms. The bottom is defined by the actual remaining-link Rayleigh form. -/
theorem fullEnergy_ge_rest (M : LocalModel n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (f : FullState n) : κ*fullLinkK f + restBottom M κ J*fullMass f ≤ fullEnergy M κ J f := by
  have h := integral_mono ((fullMass_integrable f).const_mul (restBottom M κ J))
    (frozenEnergy_integrable M κ J f)
    (fun u => (restEnergy_ge_bottom M κ J hκ hJ (f.slice u)).trans
      (restEnergy_le_frozen M κ J hJ u (f.slice u)))
  rw [integral_const_mul] at h
  unfold fullEnergy fullMass
  linarith

theorem constantLink_energy (M : LocalModel n r k) (κ J : ℝ) (φ : RestState n) :
    fullEnergy M κ J (FullState.constantLink φ) =
      restEnergy M κ J φ + J*(k:ℝ)*restMass φ := by
  have hslice (u : SU2) : (FullState.constantLink φ).slice u = φ := by
    cases φ; rfl
  have hfrozen (u : SU2) : frozenEnergy M κ J u φ =
      restEnergy M κ J φ + J*(∫ x, M.incPotential u x*φ.wave x^2 ∂restHaar n) := by
    unfold frozenEnergy frozenDensity restEnergy
    have hfun : (fun x => restDensity M κ J φ x + J*M.incPotential u x*φ.wave x^2) =
      fun x => restDensity M κ J φ x + J*(M.incPotential u x*φ.wave x^2) := by funext x; ring
    rw [hfun, integral_add (f := restDensity M κ J φ) (g := fun x => J*(M.incPotential u x*φ.wave x^2))
      (cont_integrable (restDensity_cont M κ J φ))
      (cont_integrable (continuous_const.mul
        ((M.continuous_incPotential.comp (continuous_const.prodMk continuous_id)).mul (φ.cont.pow 2)))) ,
      integral_const_mul]
    -- The multiplication in the actual density is left-associated.
  have hi : Integrable (fun z : SU2 × RestCfg n => M.incPotential z.1 z.2*φ.wave z.2^2)
      (su2Haar.prod (restHaar n)) :=
    cont_integrable (M.continuous_incPotential.mul ((φ.cont.comp continuous_snd).pow 2))
  unfold fullEnergy
  rw [fullLinkK_constantLink,mul_zero,zero_add]
  simp_rw [hslice,hfrozen]
  rw [integral_add (f := fun _ : SU2 => restEnergy M κ J φ)
    (g := fun u => J*(∫ x, M.incPotential u x*φ.wave x^2 ∂restHaar n))
    (integrable_const _) (hi.integral_prod_left.const_mul _), integral_const_mul,
    integral_integral_swap hi]
  simp_rw [integral_mul_const,M.incPotential_average,integral_const_mul]
  simp [integral_const,probReal_univ,restMass,mul_assoc]

/-- Actual strong-coupling trial energy gives the upper comparison of infima.
No assumed minimizer, spectrum or positivity of a ground state is used. -/
theorem fullBottom_le_rest (M : LocalModel n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J) :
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
theorem strong_form_relative (M : LocalModel n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (f : FullState n) :
    κ*fullLinkK f ≤ fullEnergy M κ J f - fullBottom M κ J*fullMass f + J*(k:ℝ)*fullMass f := by
  have h1 := fullEnergy_ge_rest M κ J hκ hJ f
  have h2 := mul_le_mul_of_nonneg_right (fullBottom_le_rest M κ J hκ hJ) (fullMass_nonneg f)
  nlinarith


/-- The polarization of the positive, normalized Haar packet. -/
def alpha (m : ℕ) : ℝ := 2*((m:ℝ)+1)/(2*((m:ℝ)+1)+3)

theorem alpha_nonneg (m : ℕ) : 0 ≤ alpha m := by unfold alpha; positivity
theorem alpha_le_one (m : ℕ) : alpha m ≤ 1 := by
  unfold alpha
  apply (div_le_iff₀ (by positivity)).2
  linarith

def shiftedPacket (m : ℕ) (a u : SU2) : ℝ := packet (m+1) (u*a⁻¹)

def shiftedDeriv (m : ℕ) (a : SU2) (i : Fin 3) (u : SU2) : ℝ :=
  -((m:ℝ)+1)*(u*a⁻¹).1 i.succ*(1+(u*a⁻¹).1 0)^m/
    Real.sqrt (packetMoment (2*(m+1)))

theorem shiftedPacket_cont (m : ℕ) (a : SU2) : Continuous (shiftedPacket m a) :=
  (packet_continuous (m+1)).comp (continuous_id.mul continuous_const)

theorem shiftedDeriv_cont (m : ℕ) (a : SU2) (i : Fin 3) : Continuous (shiftedDeriv m a i) := by
  unfold shiftedDeriv
  have ha := continuous_id.mul (continuous_const : Continuous (fun _ : SU2 => a⁻¹))
  exact ((continuous_const.mul ((continuous_su2_coord i.succ).comp ha)).mul
    ((continuous_const.add ((continuous_su2_coord 0).comp ha)).pow _)).div_const _

theorem shiftedPacket_hasDeriv (m : ℕ) (a : SU2) (i : Fin 3) (u : SU2) :
    HasDerivAt (fun t : ℝ => shiftedPacket m a (rotPath i t*u)) (shiftedDeriv m a i u) 0 := by
  have hh := packet_hasDeriv m i (u*a⁻¹)
  simpa only [shiftedPacket, shiftedDeriv, mul_assoc] using hh

theorem shiftedPacket_norm (m : ℕ) (a : SU2) :
    ∫ u : SU2, shiftedPacket m a u^2 ∂su2Haar = 1 := by
  unfold shiftedPacket
  rw [integral_su2Haar_mul_right a⁻¹ (fun u => packet (m+1) u^2)]
  exact packet_normalized (m+1)

theorem shiftedPacket_kinetic (m : ℕ) (a : SU2) :
    ∫ u : SU2, ∑ i : Fin 3, (shiftedDeriv m a i u)^2 ∂su2Haar =
      3*((m:ℝ)+1)^2/(4*((m:ℝ)+1)+1) := by
  change (∫ u : SU2, (∑ i : Fin 3, (-((m:ℝ)+1)*(u*a⁻¹).1 i.succ*(1+(u*a⁻¹).1 0)^m/
    Real.sqrt (packetMoment (2*(m+1))))^2) ∂su2Haar) = _
  rw [integral_su2Haar_mul_right a⁻¹ (fun u => ∑ i : Fin 3,
    (-((m:ℝ)+1)*u.1 i.succ*(1+u.1 0)^m/Real.sqrt (packetMoment (2*(m+1))))^2)]
  have h := packet_dirichlet m
  unfold dirichlet at h
  simp_rw [(packet_hasDeriv m _ _).deriv] at h
  exact h

theorem packet_trace_mean_left (m : ℕ) (a : SU2) :
    ∫ u : SU2, SU2.normTrace (a*u)*packet (m+1) u^2 ∂su2Haar = alpha m * SU2.normTrace a := by
  have h0 := packet_mean (m+1)
  have h1 := packet_imag_mean (m+1) (0 : Fin 3)
  have h2 := packet_imag_mean (m+1) (1 : Fin 3)
  have h3 := packet_imag_mean (m+1) (2 : Fin 3)
  change (∫ u : SU2, u.1 1*packet (m+1) u^2 ∂su2Haar) = 0 at h1
  change (∫ u : SU2, u.1 2*packet (m+1) u^2 ∂su2Haar) = 0 at h2
  change (∫ u : SU2, u.1 3*packet (m+1) u^2 ∂su2Haar) = 0 at h3
  have hi (i : Fin 4) : Integrable (fun u : SU2 => u.1 i*packet (m+1) u^2) su2Haar :=
    cont_integrable ((continuous_su2_coord i).mul ((packet_continuous (m+1)).pow 2))
  have hfun : (fun u : SU2 => SU2.normTrace (a*u)*packet (m+1) u^2) =
      fun u => a.1 0*(u.1 0*packet (m+1) u^2) - a.1 1*(u.1 1*packet (m+1) u^2) -
        a.1 2*(u.1 2*packet (m+1) u^2) - a.1 3*(u.1 3*packet (m+1) u^2) := by
    funext u
    change SU2.qmul a.1 u.1 0 * packet (m+1) u^2 = _
    simp only [SU2.qmul]; ring
  rw [hfun, integral_sub (f := fun u => a.1 0*(u.1 0*packet (m+1) u^2) - a.1 1*(u.1 1*packet (m+1) u^2) -
        a.1 2*(u.1 2*packet (m+1) u^2)) (g := fun u => a.1 3*(u.1 3*packet (m+1) u^2))
    ((((hi 0).const_mul _).sub ((hi 1).const_mul _)).sub ((hi 2).const_mul _)) ((hi 3).const_mul _),
    integral_sub (f := fun u => a.1 0*(u.1 0*packet (m+1) u^2) - a.1 1*(u.1 1*packet (m+1) u^2))
      (g := fun u => a.1 2*(u.1 2*packet (m+1) u^2))
      (((hi 0).const_mul _).sub ((hi 1).const_mul _)) ((hi 2).const_mul _),
    integral_sub (f := fun u => a.1 0*(u.1 0*packet (m+1) u^2)) (g := fun u => a.1 1*(u.1 1*packet (m+1) u^2))
      ((hi 0).const_mul _) ((hi 1).const_mul _)]
  simp_rw [integral_const_mul,h0,h1,h2,h3]
  simp [alpha, SU2.normTrace, Nat.cast_add]
  ring

theorem shiftedPacket_trace_mean (m : ℕ) (a s : SU2) :
    ∫ u : SU2, SU2.normTrace (s*u)*shiftedPacket m a u^2 ∂su2Haar =
      alpha m * SU2.normTrace (s*a) := by
  rw [← integral_su2Haar_mul_right a (fun u => SU2.normTrace (s*u)*shiftedPacket m a u^2)]
  have hfun : (fun u : SU2 => SU2.normTrace (s*(u*a))*shiftedPacket m a (u*a)^2) =
      fun u => SU2.normTrace ((a*s)*u)*packet (m+1) u^2 := by
    funext u
    rw [shiftedPacket, mul_assoc u a a⁻¹, mul_inv_cancel, mul_one, ← mul_assoc s u a,
      SU2.normTrace_mul_comm (s*u) a, ← mul_assoc]
  rw [hfun, packet_trace_mean_left, SU2.normTrace_mul_comm a s]

theorem LocalModel.incPotential_packet_bound (M : LocalModel n r k) (m : ℕ) (a : SU2) (x : RestCfg n) :
    (∫ u : SU2, M.incPotential u x * shiftedPacket m a u^2 ∂su2Haar) ≤
      M.incPotential a x + (k:ℝ)*(1-alpha m) := by
  have hsum : (fun u : SU2 => M.incPotential u x * shiftedPacket m a u^2) =
      fun u => ∑ p : Fin k, (1-SU2.normTrace (M.stapleHol p x*u))*shiftedPacket m a u^2 := by
    funext u; unfold LocalModel.incPotential; rw [Finset.sum_mul]
  have hi (p : Fin k) : Integrable (fun u : SU2 =>
      (1-SU2.normTrace (M.stapleHol p x*u))*shiftedPacket m a u^2) su2Haar :=
    cont_integrable ((continuous_const.sub (SU2.continuous_normTrace.comp (continuous_const.mul continuous_id))).mul
      ((shiftedPacket_cont m a).pow 2))
  rw [hsum, integral_finsetSum _ (fun p _ => hi p)]
  have he (p : Fin k) : (∫ u : SU2, (1-SU2.normTrace (M.stapleHol p x*u))*shiftedPacket m a u^2
      ∂su2Haar) = 1-alpha m*SU2.normTrace (M.stapleHol p x*a) := by
    have hfun : (fun u : SU2 => (1-SU2.normTrace (M.stapleHol p x*u))*shiftedPacket m a u^2) =
      fun u => shiftedPacket m a u^2-SU2.normTrace (M.stapleHol p x*u)*shiftedPacket m a u^2 := by
        funext u; ring
    rw [hfun, integral_sub (f := fun u => shiftedPacket m a u^2)
      (g := fun u => SU2.normTrace (M.stapleHol p x*u)*shiftedPacket m a u^2)
      (cont_integrable ((shiftedPacket_cont m a).pow 2))
      (cont_integrable ((SU2.continuous_normTrace.comp (continuous_const.mul continuous_id)).mul
        ((shiftedPacket_cont m a).pow 2))), shiftedPacket_norm, shiftedPacket_trace_mean]
  simp_rw [he]
  have hp (p : Fin k) : 1-alpha m*SU2.normTrace (M.stapleHol p x*a) ≤
      (1-SU2.normTrace (M.stapleHol p x*a))+(1-alpha m) := by
    have hh := mul_nonneg (sub_nonneg.mpr (alpha_le_one m))
      (sub_nonneg.mpr (le_trans (le_abs_self (SU2.normTrace (M.stapleHol p x*a))) (SU2.abs_normTrace_le_one (M.stapleHol p x*a))))
    nlinarith
  calc
    _ ≤ ∑ p : Fin k, ((1-SU2.normTrace (M.stapleHol p x*a))+(1-alpha m)) :=
      Finset.sum_le_sum (fun p _ => hp p)
    _ = _ := by simp [Finset.sum_add_distrib, LocalModel.incPotential, nsmul_eq_mul]; ring

/-- True translated variational packet on the selected link, tensored with a
smooth state of all the remaining links, with derivatives witnessed. -/
def FullState.packetLink (m : ℕ) (a : SU2) (φ : RestState n) : FullState n where
  wave := fun z => shiftedPacket m a z.1*φ.wave z.2
  linkGrad := fun i z => shiftedDeriv m a i z.1*φ.wave z.2
  restGrad := fun e i z => shiftedPacket m a z.1*φ.grad e i z.2
  cont := ((shiftedPacket_cont m a).comp continuous_fst).mul (φ.cont.comp continuous_snd)
  link_cont := fun i => ((shiftedDeriv_cont m a i).comp continuous_fst).mul (φ.cont.comp continuous_snd)
  rest_cont := fun e i => ((shiftedPacket_cont m a).comp continuous_fst).mul ((φ.grad_cont e i).comp continuous_snd)
  link_deriv := fun i u x => (shiftedPacket_hasDeriv m a i u).mul_const (φ.wave x)
  rest_deriv := fun e i u x => (φ.deriv_eq e i x).const_mul (shiftedPacket m a u)

theorem packetLink_mass (m : ℕ) (a : SU2) (φ : RestState n) :
    fullMass (FullState.packetLink m a φ) = restMass φ := by
  unfold fullMass restMass FullState.slice FullState.packetLink
  simp_rw [mul_pow, integral_const_mul, integral_mul_const, shiftedPacket_norm, one_mul]

theorem packetLink_kinetic (m : ℕ) (a : SU2) (φ : RestState n) :
    fullLinkK (FullState.packetLink m a φ) =
      (3*((m:ℝ)+1)^2/(4*((m:ℝ)+1)+1))*restMass φ := by
  unfold fullLinkK FullState.packetLink restMass
  simp_rw [mul_pow, ← Finset.sum_mul, integral_const_mul, integral_mul_const, shiftedPacket_kinetic]

private theorem packetLink_frozen_energy (M : LocalModel n r k) (κ J : ℝ)
    (m : ℕ) (a u : SU2) (φ : RestState n) :
    frozenEnergy M κ J u ((FullState.packetLink m a φ).slice u) =
      shiftedPacket m a u^2*restEnergy M κ J φ +
      J*(∫ x, M.incPotential u x*(shiftedPacket m a u^2*φ.wave x^2) ∂restHaar n) := by
  have hfun : (fun x => frozenDensity M κ J u ((FullState.packetLink m a φ).slice u) x) =
    fun x => shiftedPacket m a u^2*restDensity M κ J φ x +
      J*(M.incPotential u x*(shiftedPacket m a u^2*φ.wave x^2)) := by
    funext x
    unfold frozenDensity restDensity FullState.slice FullState.packetLink
    simp_rw [mul_pow, ← Finset.mul_sum]
    ring
  unfold frozenEnergy restEnergy
  rw [hfun, integral_add (f := fun x => shiftedPacket m a u^2*restDensity M κ J φ x)
    (g := fun x => J*(M.incPotential u x*(shiftedPacket m a u^2*φ.wave x^2)))
    (cont_integrable (continuous_const.mul (restDensity_cont M κ J φ)))
    (cont_integrable (continuous_const.mul
      ((M.continuous_incPotential.comp (continuous_const.prodMk continuous_id)).mul
        (continuous_const.mul (φ.cont.pow 2))))), integral_const_mul, integral_const_mul]


/-- Exact selected-link trial cost for the positive shifted plaquette form. -/
def packetCost (κ J : ℝ) (k m : ℕ) : ℝ :=
  κ*(3*((m:ℝ)+1)^2/(4*((m:ℝ)+1)+1)) + J*(k:ℝ)*(1-alpha m)

private theorem frozenEnergy_decomp (M : LocalModel n r k) (κ J : ℝ) (a : SU2) (φ : RestState n) :
    frozenEnergy M κ J a φ =
      restEnergy M κ J φ+J*(∫ x, M.incPotential a x*φ.wave x^2 ∂restHaar n) := by
  unfold frozenEnergy frozenDensity restEnergy
  have hh : (fun x => restDensity M κ J φ x + J*M.incPotential a x*φ.wave x^2) =
    fun x => restDensity M κ J φ x + J*(M.incPotential a x*φ.wave x^2) := by funext x; ring
  rw [hh, integral_add (f := restDensity M κ J φ) (g := fun x => J*(M.incPotential a x*φ.wave x^2))
    (cont_integrable (restDensity_cont M κ J φ))
    (cont_integrable (continuous_const.mul
      ((M.continuous_incPotential.comp (continuous_const.prodMk continuous_id)).mul (φ.cont.pow 2)))),
    integral_const_mul]

theorem packetLink_energy_bound (M : LocalModel n r k) (κ J : ℝ) (hJ : 0 ≤ J)
    (m : ℕ) (a : SU2) (φ : RestState n) :
    fullEnergy M κ J (FullState.packetLink m a φ) ≤
      frozenEnergy M κ J a φ + packetCost κ J k m*restMass φ := by
  have hjoint : Continuous (fun z : SU2 × RestCfg n =>
      M.incPotential z.1 z.2*(shiftedPacket m a z.1^2*φ.wave z.2^2)) :=
    M.continuous_incPotential.mul ((((shiftedPacket_cont m a).comp continuous_fst).pow 2).mul
      ((φ.cont.comp continuous_snd).pow 2))
  have hi := cont_integrable (μ := su2Haar.prod (restHaar n)) hjoint
  have hI : (∫ u : SU2, ∫ x, M.incPotential u x*(shiftedPacket m a u^2*φ.wave x^2) ∂restHaar n ∂su2Haar) ≤
      (∫ x, M.incPotential a x*φ.wave x^2 ∂restHaar n) +
        ((k:ℝ)*(1-alpha m))*restMass φ := by
    rw [integral_integral_swap hi]
    have hsum : (fun x => (M.incPotential a x+(k:ℝ)*(1-alpha m))*φ.wave x^2) =
      fun x => M.incPotential a x*φ.wave x^2 + ((k:ℝ)*(1-alpha m))*φ.wave x^2 := by funext x; ring
    have hu := integral_mono hi.integral_prod_right
      (cont_integrable (((M.continuous_incPotential.comp (continuous_const.prodMk continuous_id)).add
        continuous_const).mul (φ.cont.pow 2)))
      (fun x => by
        change (∫ u : SU2, M.incPotential u x*(shiftedPacket m a u^2*φ.wave x^2) ∂su2Haar) ≤ _
        rw [show (∫ u : SU2, M.incPotential u x*(shiftedPacket m a u^2*φ.wave x^2) ∂su2Haar) =
            (∫ u : SU2, M.incPotential u x*shiftedPacket m a u^2 ∂su2Haar)*φ.wave x^2 by
          simp_rw [← mul_assoc, integral_mul_const]]
        exact mul_le_mul_of_nonneg_right (M.incPotential_packet_bound m a x) (sq_nonneg _))
    change (∫ x, ∫ u : SU2, M.incPotential u x*(shiftedPacket m a u^2*φ.wave x^2) ∂su2Haar ∂restHaar n) ≤
      ∫ x, (M.incPotential a x+(k:ℝ)*(1-alpha m))*φ.wave x^2 ∂restHaar n at hu
    rw [hsum, integral_add (f := fun x => M.incPotential a x*φ.wave x^2)
      (g := fun x => ((k:ℝ)*(1-alpha m))*φ.wave x^2)
      (cont_integrable ((M.continuous_incPotential.comp (continuous_const.prodMk continuous_id)).mul (φ.cont.pow 2)))
      (cont_integrable (continuous_const.mul (φ.cont.pow 2))), integral_const_mul] at hu
    exact hu
  unfold fullEnergy
  rw [packetLink_kinetic]
  simp_rw [packetLink_frozen_energy]
  rw [integral_add (f := fun u : SU2 => shiftedPacket m a u^2*restEnergy M κ J φ)
    (g := fun u => J*(∫ x, M.incPotential u x*(shiftedPacket m a u^2*φ.wave x^2) ∂restHaar n))
    (cont_integrable (((shiftedPacket_cont m a).pow 2).mul continuous_const))
    (hi.integral_prod_left.const_mul _), integral_mul_const, shiftedPacket_norm, one_mul, integral_const_mul,
    frozenEnergy_decomp]
  unfold packetCost
  have h := mul_le_mul_of_nonneg_left hI hJ
  nlinarith

/-- The selected-link packet compares the full variational bottom to the bottom
of the frozen interacting fibres, retaining every incident magnetic term. -/
theorem fullBottom_le_frozen (M : LocalModel n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (m : ℕ) : fullBottom M κ J ≤ frozenBottom M κ J + packetCost κ J k m := by
  have h : fullBottom M κ J - packetCost κ J k m ≤ frozenBottom M κ J := by
    apply le_csInf (frozenRayleigh_nonempty M κ J)
    rintro v ⟨a,φ,hφ,rfl⟩
    have hu : fullBottom M κ J ≤ fullEnergy M κ J (FullState.packetLink m a φ) /
        fullMass (FullState.packetLink m a φ) :=
      csInf_le (fullRayleigh_bdd M κ J hκ hJ)
        ⟨FullState.packetLink m a φ, by rwa [packetLink_mass], rfl⟩
    rw [packetLink_mass] at hu
    have htrial := div_le_div_of_nonneg_right (packetLink_energy_bound M κ J hJ m a φ) hφ.le
    rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hφ)] at htrial
    linarith
  linarith

/-- Actual weak-coupling selected-link form comparison with exact packet cost.
It only uses the ordinary smooth Haar form domain and the infimum of the full
Rayleigh quotient, not a spectral-window assumption. -/
theorem weak_form_relative (M : LocalModel n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (m : ℕ) (f : FullState n) :
    κ*fullLinkK f ≤ fullEnergy M κ J f - fullBottom M κ J*fullMass f +
      packetCost κ J k m*fullMass f := by
  have h1 := fullEnergy_ge_frozen M κ J hκ hJ f
  have h2 := mul_le_mul_of_nonneg_right (fullBottom_le_frozen M κ J hκ hJ m) (fullMass_nonneg f)
  nlinarith


/-- Elementary analytical upper bound on the exact packet cost. -/
theorem packetCost_le_simple (κ J : ℝ) (k m : ℕ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J) :
    packetCost κ J k m ≤
      (3/4:ℝ)*κ*((m:ℝ)+1) + 3*(J*(k:ℝ))/(2*((m:ℝ)+1)) := by
  let p : ℝ := (m:ℝ)+1
  have hp : 0 < p := by dsimp [p]; positivity
  have hkin : 3*p^2/(4*p+1) ≤ (3/4:ℝ)*p := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  have heq : 1-alpha m = 3/(2*p+3) := by
    unfold alpha p
    field_simp
    ring
  have hmag : 1-alpha m ≤ 3/(2*p) := by
    rw [heq]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hk := mul_le_mul_of_nonneg_left hkin hκ
  have hm := mul_le_mul_of_nonneg_left hmag (mul_nonneg hJ (by positivity : 0 ≤ (k:ℝ)))
  change κ*(3*p^2/(4*p+1)) + J*(k:ℝ)*(1-alpha m) ≤
    (3/4:ℝ)*κ*p + 3*(J*(k:ℝ))/(2*p)
  have hm' : J*(k:ℝ)*(1-alpha m) ≤ 3*(J*(k:ℝ))/(2*p) :=
    hm.trans_eq (by ring)
  nlinarith only [hk,hm']

/-- Select an integer packet analytically, without any numerical certificate.
The cost is O(sqrt(κ J k)+κ), independently of the size of the environment. -/
theorem packetCost_exists_sqrt (κ J : ℝ) (k : ℕ) (hκ : 0 < κ) (hJ : 0 ≤ J) :
    ∃ m : ℕ, packetCost κ J k m ≤ (3/2:ℝ)*κ*(Real.sqrt (2*J*(k:ℝ)/κ)+1) := by
  let a := Real.sqrt (2*J*(k:ℝ)/κ)
  let m := ⌈a⌉₊
  let p := (m:ℝ)+1
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hp : 0 < p := by dsimp [p]; positivity
  have hal : a ≤ p := by
    dsimp [p,m]
    linarith [Nat.le_ceil a]
  have hpu : p ≤ a+2 := by
    dsimp [p,m]
    linarith [Nat.ceil_lt_add_one ha]
  have ha2 : a^2 = 2*J*(k:ℝ)/κ := Real.sq_sqrt (by positivity)
  have hD : J*(k:ℝ)=κ*a^2/2 := by
    rw [ha2]; field_simp
  have hmag : 3*(J*(k:ℝ))/(2*p) ≤ (3/4:ℝ)*κ*a := by
    apply (div_le_iff₀ (by positivity)).2
    rw [hD]
    have h := mul_le_mul_of_nonneg_left hal (mul_nonneg hκ.le ha)
    nlinarith
  have hkin := mul_le_mul_of_nonneg_left hpu (show 0 ≤ (3/4:ℝ)*κ by positivity)
  refine ⟨m, (packetCost_le_simple κ J k m hκ.le hJ).trans ?_⟩
  change (3/4:ℝ)*κ*p + 3*(J*(k:ℝ))/(2*p) ≤ (3/2:ℝ)*κ*(a+1)
  nlinarith

/-- Volume-independent weak-coupling bound from the actual form and exact
integer packet; the number k counts only incident plaquettes. -/
theorem weak_form_relative_sqrt (M : LocalModel n r k) (κ J : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J)
    (f : FullState n) :
    κ*fullLinkK f ≤ fullEnergy M κ J f - fullBottom M κ J*fullMass f +
      ((3/2:ℝ)*κ*(Real.sqrt (2*J*(k:ℝ)/κ)+1))*fullMass f := by
  obtain ⟨m,hm⟩ := packetCost_exists_sqrt κ J k hκ hJ
  have h := weak_form_relative M κ J hκ.le hJ m f
  have h2 := mul_le_mul_of_nonneg_right hm (fullMass_nonneg f)
  linarith

/-- Actual normalized real form states whose Rayleigh energy lies within b of its
variational bottom obey the strong-coupling local electric bound. -/
theorem strong_form_low_energy (M : LocalModel n r k) (κ J b : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (f : FullState n) (hm : fullMass f = 1)
    (hb : fullEnergy M κ J f ≤ fullBottom M κ J + b) :
    κ*fullLinkK f ≤ b + J*(k:ℝ) := by
  have h := strong_form_relative M κ J hκ hJ f
  rw [hm, mul_one, mul_one] at h
  linarith

theorem weak_form_low_energy (M : LocalModel n r k) (κ J b : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J)
    (f : FullState n) (hm : fullMass f = 1)
    (hb : fullEnergy M κ J f ≤ fullBottom M κ J + b) :
    κ*fullLinkK f ≤ b + (3/2:ℝ)*κ*(Real.sqrt (2*J*(k:ℝ)/κ)+1) := by
  have h := weak_form_relative_sqrt M κ J hκ hJ f
  rw [hm, mul_one, mul_one] at h
  linarith


/-- Cyclic rotation and inversion reduce an actual plaquette with one selected
positive or negative link to the form used by the variational model. -/
theorem four_link_trace_slots (u a b c : SU2) :
    SU2.normTrace (u*a*b*c) = SU2.normTrace (a*b*c*u) ∧
    SU2.normTrace (a*u*b*c) = SU2.normTrace (b*c*a*u) ∧
    SU2.normTrace (a*b*u*c) = SU2.normTrace (c*a*b*u) := by
  constructor
  · rw [show u*a*b*c = u*(a*b*c) by simp [mul_assoc], SU2.normTrace_mul_comm]
  constructor
  · rw [show a*u*b*c = (a*u)*(b*c) by simp [mul_assoc], SU2.normTrace_mul_comm]
    simp [mul_assoc]
  · rw [SU2.normTrace_mul_comm (a*b*u) c]
    simp [mul_assoc]

theorem trace_inverse_slot (u s : SU2) :
    SU2.normTrace (s*u⁻¹) = SU2.normTrace (s⁻¹*u) := by
  rw [← SU2.normTrace_inv (s*u⁻¹)]
  simp only [mul_inv_rev, inv_inv]
  exact SU2.normTrace_mul_comm u s⁻¹

def SignedLink.flip {n : ℕ} (a : SignedLink n) : SignedLink n := ⟨a.link,!a.inverse⟩

theorem SignedLink.flip_eval {n : ℕ} (a : SignedLink n) (x : RestCfg n) :
    a.flip.eval x = (a.eval x)⁻¹ := by
  cases a with
  | mk e inv =>
    cases inv <;> simp [SignedLink.flip,SignedLink.eval]

/-- Every negative selected slot may use the reversed triple with all three
other orientations flipped: its true trace then has a positive selected link. -/
theorem negative_staple_trace (s : Fin 3 → SignedLink n) (x : RestCfg n) (u : SU2) :
    SU2.normTrace ((s 0).eval x * (s 1).eval x * (s 2).eval x * u⁻¹) =
      SU2.normTrace (((s 2).flip.eval x)*((s 1).flip.eval x)*((s 0).flip.eval x)*u) := by
  rw [trace_inverse_slot]
  simp [SignedLink.flip_eval, mul_inv_rev, mul_assoc]

/-- Complex smooth states are represented by their actual real and imaginary
wavefunctions with genuine left derivative witnesses. -/
structure ComplexFullState (n : ℕ) where
  re : FullState n
  im : FullState n

def ComplexFullState.wave (f : ComplexFullState n) (z : SU2 × RestCfg n) : ℂ :=
  (f.re.wave z : ℂ) + (f.im.wave z : ℂ)*Complex.I

def complexMass (f : ComplexFullState n) : ℝ := fullMass f.re + fullMass f.im

def complexLinkK (f : ComplexFullState n) : ℝ := fullLinkK f.re + fullLinkK f.im

def complexEnergy (M : LocalModel n r k) (κ J : ℝ) (f : ComplexFullState n) : ℝ :=
  fullEnergy M κ J f.re + fullEnergy M κ J f.im

/-- The complex mass is exactly the genuine L² mass in iterated Haar variables. -/
theorem complexMass_eq_integral (f : ComplexFullState n) :
    complexMass f = ∫ u : SU2, ∫ x, Complex.normSq (f.wave (u,x)) ∂restHaar n ∂su2Haar := by
  have hpt (u : SU2) (x : RestCfg n) :
      Complex.normSq (f.wave (u,x)) = f.re.wave (u,x)^2 + f.im.wave (u,x)^2 := by
    simp [ComplexFullState.wave, Complex.normSq_apply, pow_two]
  simp_rw [hpt]
  have h1 := fullMass_integrable f.re
  have h2 := fullMass_integrable f.im
  unfold complexMass fullMass
  have heq (u : SU2) :
      (∫ x, f.re.wave (u,x)^2 + f.im.wave (u,x)^2 ∂restHaar n) =
        restMass (f.re.slice u)+restMass (f.im.slice u) := by
    unfold restMass FullState.slice
    exact integral_add
      (cont_integrable ((f.re.cont.comp (continuous_const.prodMk continuous_id)).pow 2))
      (cont_integrable ((f.im.cont.comp (continuous_const.prodMk continuous_id)).pow 2))
  simp_rw [heq]
  rw [integral_add h1 h2]

/-- Extension of the actual local form estimate to complex wavefunctions by
the exact real/imaginary splitting of the Dirichlet and magnetic forms. -/
theorem complex_strong_form_relative (M : LocalModel n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (f : ComplexFullState n) :
    κ*complexLinkK f ≤ complexEnergy M κ J f-fullBottom M κ J*complexMass f +
      J*(k:ℝ)*complexMass f := by
  have h1 := strong_form_relative M κ J hκ hJ f.re
  have h2 := strong_form_relative M κ J hκ hJ f.im
  unfold complexLinkK complexEnergy complexMass
  nlinarith

theorem complex_weak_form_relative_sqrt (M : LocalModel n r k) (κ J : ℝ) (hκ : 0 < κ) (hJ : 0 ≤ J)
    (f : ComplexFullState n) :
    κ*complexLinkK f ≤ complexEnergy M κ J f-fullBottom M κ J*complexMass f +
      ((3/2:ℝ)*κ*(Real.sqrt (2*J*(k:ℝ)/κ)+1))*complexMass f := by
  have h1 := weak_form_relative_sqrt M κ J hκ hJ f.re
  have h2 := weak_form_relative_sqrt M κ J hκ hJ f.im
  unfold complexLinkK complexEnergy complexMass
  nlinarith

/-- The independently defined real and complex Rayleigh bottoms agree, not a
circular identification of a spectral gap. -/
def complexRayleigh (M : LocalModel n r k) (κ J : ℝ) : Set ℝ :=
  {v | ∃ f : ComplexFullState n, 0 < complexMass f ∧ v = complexEnergy M κ J f / complexMass f}

def complexBottom (M : LocalModel n r k) (κ J : ℝ) : ℝ := sInf (complexRayleigh M κ J)

def FullState.zero (n : ℕ) : FullState n where
  wave := fun _ => 0
  linkGrad := fun _ _ => 0
  restGrad := fun _ _ _ => 0
  cont := continuous_const
  link_cont := fun _ => continuous_const
  rest_cont := fun _ _ => continuous_const
  link_deriv := fun _ _ _ => hasDerivAt_const _ _
  rest_deriv := fun _ _ _ _ => hasDerivAt_const _ _

theorem fullMass_zero : fullMass (FullState.zero n) = 0 := by
  simp [fullMass, restMass, FullState.zero, FullState.slice]

theorem fullEnergy_zero (M : LocalModel n r k) (κ J : ℝ) : fullEnergy M κ J (FullState.zero n) = 0 := by
  simp [fullEnergy, fullLinkK, frozenEnergy, frozenDensity, restDensity, FullState.zero, FullState.slice]

theorem fullBottom_le_energy (M : LocalModel n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (f : FullState n) : fullBottom M κ J * fullMass f ≤ fullEnergy M κ J f := by
  by_cases h : 0 < fullMass f
  · apply (le_div_iff₀ h).mp
    exact csInf_le (fullRayleigh_bdd M κ J hκ hJ) ⟨f,h,rfl⟩
  · have hm : fullMass f = 0 := le_antisymm (le_of_not_gt h) (fullMass_nonneg f)
    rw [hm,mul_zero]
    exact fullEnergy_nonneg M κ J hκ hJ f

theorem complexBottom_eq_real (M : LocalModel n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J) :
    complexBottom M κ J = fullBottom M κ J := by
  have hne : (complexRayleigh M κ J).Nonempty := by
    refine ⟨_, ⟨FullState.constantLink (RestState.constant n),FullState.zero n⟩, ?_, rfl⟩
    simp [complexMass, fullMass_constantLink, restMass_constant, fullMass_zero]
  have hbdd : BddBelow (complexRayleigh M κ J) := by
    use 0
    rintro v ⟨f,hf,rfl⟩
    exact div_nonneg (add_nonneg (fullEnergy_nonneg M κ J hκ hJ f.re)
      (fullEnergy_nonneg M κ J hκ hJ f.im)) hf.le
  apply le_antisymm
  · apply le_csInf (fullRayleigh_nonempty M κ J)
    rintro v ⟨f,hf,rfl⟩
    have hu : complexBottom M κ J ≤ complexEnergy M κ J ⟨f,FullState.zero n⟩ /
        complexMass ⟨f,FullState.zero n⟩ :=
      csInf_le hbdd ⟨⟨f,FullState.zero n⟩, by simpa [complexMass,fullMass_zero] using hf,rfl⟩
    simpa [complexEnergy,complexMass,fullMass_zero,fullEnergy_zero] using hu
  · apply le_csInf hne
    rintro v ⟨f,hf,rfl⟩
    apply (le_div_iff₀ hf).2
    have h1 := fullBottom_le_energy M κ J hκ hJ f.re
    have h2 := fullBottom_le_energy M κ J hκ hJ f.im
    unfold complexMass complexEnergy
    nlinarith

end YMMassGap.QuantumRigidity.SU2HamiltonianForm
