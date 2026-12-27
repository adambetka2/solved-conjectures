module

public import MassGap.QuantumRigidity.SUNPacket

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open MeasureTheory Set Real Topology
open YMMassGap.SUNRigidity

namespace YMMassGap.QuantumRigidity.SUNHamiltonianForm

variable {N : ℕ} [Fact (2 ≤ N)] {n r k : ℕ}

private theorem cont_integrable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {F : X → ℝ} (hF : Continuous F) :
    Integrable F μ := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def shiftedPacket (R : ℝ) (a u : SUN N) : ℝ :=
  capPacket R (u*a⁻¹) / Real.sqrt (capMass (N := N) R)

def shiftedDeriv (R : ℝ) (a : SUN N) (i : Axis N) (u : SUN N) : ℝ :=
  capPacketGrad R (sunLieBasis N i) (u*a⁻¹) / Real.sqrt (capMass (N := N) R)

theorem shiftedPacket_cont (R : ℝ) (a : SUN N) : Continuous (shiftedPacket R a) :=
  ((capPacket_cont R).comp (continuous_id.mul continuous_const)).div_const _

theorem shiftedDeriv_cont (R : ℝ) (a : SUN N) (i : Axis N) :
    Continuous (shiftedDeriv R a i) :=
  ((capPacketGrad_cont R (sunLieBasis N i)).comp
    (continuous_id.mul continuous_const)).div_const _

theorem shiftedPacket_hasDeriv (R : ℝ) (hR : 0 < R) (a : SUN N) (i : Axis N) (u : SUN N) :
    HasDerivAt (fun t : ℝ => shiftedPacket R a (axisPath N i t*u))
      (shiftedDeriv R a i u) 0 := by
  simpa only [shiftedPacket, shiftedDeriv, axisPath, mul_assoc] using
    (capPacket_hasDeriv R (sunLieBasis N i) (u*a⁻¹) hR).div_const
      (Real.sqrt (capMass (N := N) R))

theorem shiftedPacket_norm (R : ℝ) (hR : 0 < R) (a : SUN N) :
    ∫ u : SUN N, shiftedPacket R a u^2 ∂sunHaar N = 1 := by
  unfold shiftedPacket
  simp_rw [div_pow, div_eq_mul_inv, integral_mul_const]
  rw [Real.sq_sqrt (capMass_pos (N := N) hR).le,
    integral_mul_right_eq_self (μ := sunHaar N) (fun u => capPacket R u^2) a⁻¹]
  change capMass (N := N) R / capMass (N := N) R = 1
  exact div_self (capMass_pos (N := N) hR).ne'

theorem shiftedPacket_kinetic (R : ℝ) (hR : 0 < R) (a : SUN N) :
    (∫ u : SUN N, ∑ i : Axis N, shiftedDeriv R a i u^2 ∂sunHaar N) =
      capK (N := N) R / capMass (N := N) R := by
  unfold shiftedDeriv
  simp_rw [div_pow, ← Finset.sum_div, div_eq_mul_inv, integral_mul_const]
  rw [Real.sq_sqrt (capMass_pos (N := N) hR).le,
    integral_mul_right_eq_self (μ := sunHaar N)
      (fun u => ∑ i : Axis N, capPacketGrad R (sunLieBasis N i) u^2) a⁻¹]
  rfl

theorem shiftedPacket_trace_bound (R : ℝ) (hR : 0 < R) (a s : SUN N) :
    normTrace (s*a) - R^2/(2*(N:ℝ)) ≤
      ∫ u : SUN N, normTrace (s*u)*shiftedPacket R a u^2 ∂sunHaar N := by
  let f : SUN N → ℝ := fun u => normTrace (s*u)*shiftedPacket R a u^2
  have he := integral_mul_right_eq_self (μ := sunHaar N) f a
  change _ ≤ ∫ u, f u ∂sunHaar N
  rw [← he]
  have hfun : (fun u : SUN N => f (u*a)) =
      fun u => (capPacket R u^2 * normTrace ((a*s)*u)) / capMass (N := N) R := by
    funext u
    dsimp [f,shiftedPacket]
    rw [mul_assoc u a a⁻¹, mul_inv_cancel, mul_one, div_pow,
      Real.sq_sqrt (capMass_pos (N := N) hR).le,
      ← mul_assoc s u a, normTrace_mul_comm (s*u) a, ← mul_assoc a s u]
    ring
  rw [hfun]
  simp_rw [div_eq_mul_inv, integral_mul_const]
  rw [← div_eq_mul_inv]
  have hh := (abs_le.mp (capPacket_trace_bound hR (a*s))).1
  have hmass := capMass_pos (N := N) hR
  apply (le_div_iff₀ hmass).mpr
  rw [normTrace_mul_comm s a]
  nlinarith

theorem LocalModel.incPotential_packet_bound (M : LocalModel N n r k) (R : ℝ)
    (hR : 0 < R) (a : SUN N) (x : RestCfg N n) :
    (∫ u : SUN N, M.incPotential u x * shiftedPacket R a u^2 ∂sunHaar N) ≤
      M.incPotential a x + (k:ℝ)*(R^2/(2*(N:ℝ))) := by
  have hsum : (fun u : SUN N => M.incPotential u x * shiftedPacket R a u^2) =
      fun u => ∑ p : Fin k, (1-normTrace (M.stapleHol p x*u))*shiftedPacket R a u^2 := by
    funext u; unfold LocalModel.incPotential; rw [Finset.sum_mul]
  have hi (p : Fin k) : Integrable (fun u : SUN N =>
      (1-normTrace (M.stapleHol p x*u))*shiftedPacket R a u^2) (sunHaar N) :=
    cont_integrable ((continuous_const.sub (continuous_normTrace.comp (continuous_const.mul continuous_id))).mul
      ((shiftedPacket_cont R a).pow 2))
  rw [hsum, integral_finsetSum _ (fun p _ => hi p)]
  have he (p : Fin k) : (∫ u : SUN N, (1-normTrace (M.stapleHol p x*u))*shiftedPacket R a u^2
      ∂sunHaar N) ≤ (1-normTrace (M.stapleHol p x*a)) + R^2/(2*(N:ℝ)) := by
    have hfun : (fun u : SUN N => (1-normTrace (M.stapleHol p x*u))*shiftedPacket R a u^2) =
      fun u => shiftedPacket R a u^2-normTrace (M.stapleHol p x*u)*shiftedPacket R a u^2 := by
        funext u; ring
    rw [hfun, integral_sub (f := fun u => shiftedPacket R a u^2)
      (g := fun u => normTrace (M.stapleHol p x*u)*shiftedPacket R a u^2)
      (cont_integrable ((shiftedPacket_cont R a).pow 2))
      (cont_integrable ((continuous_normTrace.comp (continuous_const.mul continuous_id)).mul
        ((shiftedPacket_cont R a).pow 2))), shiftedPacket_norm R hR]
    linarith [shiftedPacket_trace_bound R hR a (M.stapleHol p x)]
  calc
    _ ≤ ∑ p : Fin k, ((1-normTrace (M.stapleHol p x*a))+R^2/(2*(N:ℝ))) :=
      Finset.sum_le_sum (fun p _ => he p)
    _ = _ := by simp [Finset.sum_add_distrib, LocalModel.incPotential, nsmul_eq_mul]
/-- True translated variational packet on the selected link, tensored with a
smooth state of all the remaining links, with derivatives witnessed. -/
def FullState.packetLink (R : ℝ) (hR : 0 < R) (a : SUN N) (φ : RestState N n) : FullState N n where
  wave := fun z => shiftedPacket R a z.1*φ.wave z.2
  linkGrad := fun i z => shiftedDeriv R a i z.1*φ.wave z.2
  restGrad := fun e i z => shiftedPacket R a z.1*φ.grad e i z.2
  cont := ((shiftedPacket_cont R a).comp continuous_fst).mul (φ.cont.comp continuous_snd)
  link_cont := fun i => ((shiftedDeriv_cont R a i).comp continuous_fst).mul (φ.cont.comp continuous_snd)
  rest_cont := fun e i => ((shiftedPacket_cont R a).comp continuous_fst).mul ((φ.grad_cont e i).comp continuous_snd)
  link_deriv := fun i u x => (shiftedPacket_hasDeriv R hR a i u).mul_const (φ.wave x)
  rest_deriv := fun e i u x => (φ.deriv_eq e i x).const_mul (shiftedPacket R a u)

theorem packetLink_mass (R : ℝ) (hR : 0 < R) (a : SUN N) (φ : RestState N n) :
    fullMass (FullState.packetLink R hR a φ) = restMass φ := by
  unfold fullMass restMass FullState.slice FullState.packetLink
  simp_rw [mul_pow, integral_const_mul, integral_mul_const, shiftedPacket_norm R hR, one_mul]

theorem packetLink_kinetic (R : ℝ) (hR : 0 < R) (a : SUN N) (φ : RestState N n) :
    fullLinkK (FullState.packetLink R hR a φ) =
      (capK (N := N) R / capMass (N := N) R)*restMass φ := by
  unfold fullLinkK FullState.packetLink restMass
  simp_rw [mul_pow, ← Finset.sum_mul, integral_const_mul, integral_mul_const, shiftedPacket_kinetic R hR]

private theorem packetLink_frozen_energy (M : LocalModel N n r k) (κ J : ℝ)
    (R : ℝ) (hR : 0 < R) (a u : SUN N) (φ : RestState N n) :
    frozenEnergy M κ J u ((FullState.packetLink R hR a φ).slice u) =
      shiftedPacket R a u^2*restEnergy M κ J φ +
      J*(∫ x, M.incPotential u x*(shiftedPacket R a u^2*φ.wave x^2) ∂restHaar N n) := by
  have hfun : (fun x => frozenDensity M κ J u ((FullState.packetLink R hR a φ).slice u) x) =
    fun x => shiftedPacket R a u^2*restDensity M κ J φ x +
      J*(M.incPotential u x*(shiftedPacket R a u^2*φ.wave x^2)) := by
    funext x
    unfold frozenDensity restDensity FullState.slice FullState.packetLink
    simp_rw [mul_pow, ← Finset.mul_sum]
    ring
  unfold frozenEnergy restEnergy
  rw [hfun, integral_add (f := fun x => shiftedPacket R a u^2*restDensity M κ J φ x)
    (g := fun x => J*(M.incPotential u x*(shiftedPacket R a u^2*φ.wave x^2)))
    (cont_integrable (continuous_const.mul (restDensity_cont M κ J φ)))
    (cont_integrable (continuous_const.mul
      ((M.continuous_incPotential.comp (continuous_const.prodMk continuous_id)).mul
        (continuous_const.mul (φ.cont.pow 2))))), integral_const_mul, integral_const_mul]


/-- Exact selected-link trial cost for the positive shifted plaquette form. -/
def packetCost (κ J : ℝ) (k : ℕ) (R : ℝ) : ℝ :=
  κ*(capK (N := N) R / capMass (N := N) R) + J*(k:ℝ)*(R^2/(2*(N:ℝ)))

private theorem frozenEnergy_decomp (M : LocalModel N n r k) (κ J : ℝ) (a : SUN N) (φ : RestState N n) :
    frozenEnergy M κ J a φ =
      restEnergy M κ J φ+J*(∫ x, M.incPotential a x*φ.wave x^2 ∂restHaar N n) := by
  unfold frozenEnergy frozenDensity restEnergy
  have hh : (fun x => restDensity M κ J φ x + J*M.incPotential a x*φ.wave x^2) =
    fun x => restDensity M κ J φ x + J*(M.incPotential a x*φ.wave x^2) := by funext x; ring
  rw [hh, integral_add (f := restDensity M κ J φ) (g := fun x => J*(M.incPotential a x*φ.wave x^2))
    (cont_integrable (restDensity_cont M κ J φ))
    (cont_integrable (continuous_const.mul
      ((M.continuous_incPotential.comp (continuous_const.prodMk continuous_id)).mul (φ.cont.pow 2)))),
    integral_const_mul]

theorem packetLink_energy_bound (M : LocalModel N n r k) (κ J : ℝ) (hJ : 0 ≤ J)
    (R : ℝ) (hR : 0 < R) (a : SUN N) (φ : RestState N n) :
    fullEnergy M κ J (FullState.packetLink R hR a φ) ≤
      frozenEnergy M κ J a φ + packetCost (N := N) κ J k R*restMass φ := by
  have hjoint : Continuous (fun z : SUN N × RestCfg N n =>
      M.incPotential z.1 z.2*(shiftedPacket R a z.1^2*φ.wave z.2^2)) :=
    M.continuous_incPotential.mul ((((shiftedPacket_cont R a).comp continuous_fst).pow 2).mul
      ((φ.cont.comp continuous_snd).pow 2))
  have hi := cont_integrable (μ := (sunHaar N).prod (restHaar N n)) hjoint
  have hI : (∫ u : SUN N, ∫ x, M.incPotential u x*(shiftedPacket R a u^2*φ.wave x^2) ∂restHaar N n ∂(sunHaar N)) ≤
      (∫ x, M.incPotential a x*φ.wave x^2 ∂restHaar N n) +
        ((k:ℝ)*(R^2/(2*(N:ℝ))))*restMass φ := by
    rw [integral_integral_swap hi]
    have hsum : (fun x => (M.incPotential a x+(k:ℝ)*(R^2/(2*(N:ℝ))))*φ.wave x^2) =
      fun x => M.incPotential a x*φ.wave x^2 + ((k:ℝ)*(R^2/(2*(N:ℝ))))*φ.wave x^2 := by funext x; ring
    have hu := integral_mono hi.integral_prod_right
      (cont_integrable (((M.continuous_incPotential.comp (continuous_const.prodMk continuous_id)).add
        continuous_const).mul (φ.cont.pow 2)))
      (fun x => by
        change (∫ u : SUN N, M.incPotential u x*(shiftedPacket R a u^2*φ.wave x^2) ∂(sunHaar N)) ≤ _
        rw [show (∫ u : SUN N, M.incPotential u x*(shiftedPacket R a u^2*φ.wave x^2) ∂(sunHaar N)) =
            (∫ u : SUN N, M.incPotential u x*shiftedPacket R a u^2 ∂(sunHaar N))*φ.wave x^2 by
          simp_rw [← mul_assoc, integral_mul_const]]
        exact mul_le_mul_of_nonneg_right (M.incPotential_packet_bound R hR a x) (sq_nonneg _))
    change (∫ x, ∫ u : SUN N, M.incPotential u x*(shiftedPacket R a u^2*φ.wave x^2) ∂(sunHaar N) ∂restHaar N n) ≤
      ∫ x, (M.incPotential a x+(k:ℝ)*(R^2/(2*(N:ℝ))))*φ.wave x^2 ∂restHaar N n at hu
    rw [hsum, integral_add (f := fun x => M.incPotential a x*φ.wave x^2)
      (g := fun x => ((k:ℝ)*(R^2/(2*(N:ℝ))))*φ.wave x^2)
      (cont_integrable ((M.continuous_incPotential.comp (continuous_const.prodMk continuous_id)).mul (φ.cont.pow 2)))
      (cont_integrable (continuous_const.mul (φ.cont.pow 2))), integral_const_mul] at hu
    exact hu
  unfold fullEnergy
  rw [packetLink_kinetic R hR]
  simp_rw [packetLink_frozen_energy M κ J R hR]
  rw [integral_add (f := fun u : SUN N => shiftedPacket R a u^2*restEnergy M κ J φ)
    (g := fun u => J*(∫ x, M.incPotential u x*(shiftedPacket R a u^2*φ.wave x^2) ∂restHaar N n))
    (cont_integrable (((shiftedPacket_cont R a).pow 2).mul continuous_const))
    (hi.integral_prod_left.const_mul _), integral_mul_const, shiftedPacket_norm R hR, one_mul, integral_const_mul,
    frozenEnergy_decomp]
  unfold packetCost
  have h := mul_le_mul_of_nonneg_left hI hJ
  nlinarith

/-- The selected-link packet compares the full variational bottom to the bottom
of the frozen interacting fibres, retaining every incident magnetic term. -/
theorem fullBottom_le_frozen (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (R : ℝ) (hR : 0 < R) : fullBottom M κ J ≤ frozenBottom M κ J + packetCost (N := N) κ J k R := by
  have h : fullBottom M κ J - packetCost (N := N) κ J k R ≤ frozenBottom M κ J := by
    apply le_csInf (frozenRayleigh_nonempty M κ J)
    rintro v ⟨a,φ,hφ,rfl⟩
    have hu : fullBottom M κ J ≤ fullEnergy M κ J (FullState.packetLink R hR a φ) /
        fullMass (FullState.packetLink R hR a φ) :=
      csInf_le (fullRayleigh_bdd M κ J hκ hJ)
        ⟨FullState.packetLink R hR a φ, by rwa [packetLink_mass R hR], rfl⟩
    rw [packetLink_mass R hR] at hu
    have htrial := div_le_div_of_nonneg_right (packetLink_energy_bound M κ J hJ R hR a φ) hφ.le
    rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hφ)] at htrial
    linarith
  linarith

/-- Actual weak-coupling selected-link form comparison with exact packet cost.
It only uses the ordinary smooth Haar form domain and the infimum of the full
Rayleigh quotient, not a spectral-window assumption. -/
theorem weak_form_relative (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 ≤ κ) (hJ : 0 ≤ J)
    (R : ℝ) (hR : 0 < R) (f : FullState N n) :
    κ*fullLinkK f ≤ fullEnergy M κ J f - fullBottom M κ J*fullMass f +
      packetCost (N := N) κ J k R*fullMass f := by
  have h1 := fullEnergy_ge_frozen M κ J hκ hJ f
  have h2 := mul_le_mul_of_nonneg_right (fullBottom_le_frozen M κ J hκ hJ R hR) (fullMass_nonneg f)
  nlinarith



/-- A coupling-optimized local bound with a constant depending only on the
actual gauge group. No assumed gap, no chart-volume estimate and no lattice
volume enters the proof. -/
theorem weak_form_relative_uniform (N : ℕ) [Fact (2 ≤ N)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n r k : ℕ} (M : LocalModel N n r k) (κ J : ℝ),
      0 < κ → 0 ≤ J → ∀ f : FullState N n,
      κ*fullLinkK f ≤ fullEnergy M κ J f - fullBottom M κ J*fullMass f +
        C*Real.sqrt (κ*(κ+J*(k:ℝ)))*fullMass f := by
  obtain ⟨C,hC,hK⟩ := capK_over_mass_bound N
  refine ⟨C+1, by linarith, ?_⟩
  intro n r k M κ J hκ hJ f
  let A : ℝ := κ+J*(k:ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  let q := Real.sqrt (κ/A)
  have hq : 0 < q := Real.sqrt_pos.2 (div_pos hκ hA)
  let R := Real.sqrt q
  have hR : 0 < R := Real.sqrt_pos.2 hq
  have hR2 : R^2 = q := Real.sq_sqrt hq.le
  have hq2 : q^2 = κ/A := Real.sq_sqrt (div_nonneg hκ.le hA.le)
  have hscale : A*q = Real.sqrt (κ*A) := by
    have hh : (A*q)^2 = κ*A := by
      rw [mul_pow, hq2]
      field_simp
    rw [← hh, Real.sqrt_sq (mul_nonneg hA.le hq.le)]
  have helectric : κ/q = A*q := by
    apply (div_eq_iff (ne_of_gt hq)).2
    rw [mul_assoc, ← pow_two, hq2]
    field_simp
  have hk : capK (N := N) R / capMass (N := N) R ≤ C/R^2 :=
    (div_le_iff₀ (capMass_pos (N := N) hR)).2 (hK R hR)
  have hkcost : κ*(capK (N := N) R / capMass (N := N) R) ≤
      C*Real.sqrt (κ*A) := by
    calc
      _ ≤ κ*(C/R^2) := mul_le_mul_of_nonneg_left hk hκ.le
      _ = C*(κ/q) := by rw [hR2]; ring
      _ = _ := by rw [helectric, hscale]
  have hn : (1:ℝ) ≤ 2*(N:ℝ) := by
    have hh : 2 ≤ N := Fact.out
    have hhh : (2:ℝ) ≤ N := by exact_mod_cast hh
    linarith
  have hmag : J*(k:ℝ)*(R^2/(2*(N:ℝ))) ≤ Real.sqrt (κ*A) := by
    rw [← hscale, hR2]
    have hq' : q/(2*(N:ℝ)) ≤ q := by
      apply (div_le_iff₀ (by linarith : 0 < 2*(N:ℝ))).2
      nlinarith
    calc
      _ ≤ J*(k:ℝ)*q := mul_le_mul_of_nonneg_left hq' (by positivity)
      _ ≤ A*q := by gcongr; dsimp [A]; linarith
  have hp : packetCost (N := N) κ J k R ≤ (C+1)*Real.sqrt (κ*A) := by
    unfold packetCost
    nlinarith
  have hmain := weak_form_relative M κ J hκ.le hJ R hR f
  have hmul := mul_le_mul_of_nonneg_right hp (fullMass_nonneg f)
  dsimp [A] at hmul
  linarith

theorem complex_weak_form_relative_uniform (N : ℕ) [Fact (2 ≤ N)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n r k : ℕ} (M : LocalModel N n r k) (κ J : ℝ),
      0 < κ → 0 ≤ J → ∀ f : ComplexFullState N n,
      κ*complexLinkK f ≤ complexEnergy M κ J f - complexBottom M κ J*complexMass f +
        C*Real.sqrt (κ*(κ+J*(k:ℝ)))*complexMass f := by
  obtain ⟨C,hC,h⟩ := weak_form_relative_uniform N
  refine ⟨C,hC,?_⟩
  intro n r k M κ J hκ hJ f
  have h1 := h M κ J hκ hJ f.re
  have h2 := h M κ J hκ hJ f.im
  rw [complexBottom_eq_real M κ J hκ.le hJ]
  unfold complexEnergy complexLinkK complexMass
  nlinarith


end YMMassGap.QuantumRigidity.SUNHamiltonianForm
