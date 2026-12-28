module

public import MassGap.QuantumRigidity.FullGraph

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open scoped BigOperators ENNReal
open MeasureTheory Set Real Topology Filter
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
namespace YMMassGap
namespace SUNRigidity
variable {N n r k : ℕ} [Fact (2 ≤ N)]

def rootPotential (M : LocalModel N n r k) (J : ℝ) : C(RestCfg N (n+1),ℝ) :=
  ⟨fun x => Real.sqrt (fullPotential M J x), (fullPotential_cont M J).sqrt⟩

def rootMultiplier (M : LocalModel N n r k) (J : ℝ) :
    WaveHilbert N (n+1) →L[ℝ] WaveHilbert N (n+1) :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (restHaar N (n+1)) ∞ 2 2
    (ContinuousMap.toLp ∞ (restHaar N (n+1)) ℝ (rootPotential M J))

def potentialInclusion (M : LocalModel N n r k) (J : ℝ) :
    closedGraph N (n+1) →L[ℝ] WaveHilbert N (n+1) :=
  (rootMultiplier M J).comp graphInclusion

theorem rootMultiplier_core (M : LocalModel N n r k) (J : ℝ) (f : RestState N (n+1)) :
    rootMultiplier M J (waveLp f) =
      ContinuousMap.toLp 2 (restHaar N (n+1)) ℝ (rootPotential M J * coreMap f) := by
  apply Lp.ext
  unfold rootMultiplier
  rw [ContinuousLinearMap.holderL_apply_apply]
  have h := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder
    (ContinuousMap.toLp ∞ (restHaar N (n+1)) ℝ (rootPotential M J)) (waveLp f)
    (r := 2)
  have h1 := (rootPotential M J).coeFn_toLp (p := ∞) (𝕜 := ℝ) (restHaar N (n+1))
  have h2 := (coreMap f).coeFn_toLp (p := 2) (𝕜 := ℝ) (restHaar N (n+1))
  have h3 := (rootPotential M J * coreMap f).coeFn_toLp (p := 2) (𝕜 := ℝ) (restHaar N (n+1))
  filter_upwards [h,h1,h2,h3] with x hx hx1 hx2 hx3
  change _ = _ at hx
  rw [hx,hx3]
  change ((ContinuousMap.toLp ∞ (restHaar N (n+1)) ℝ (rootPotential M J)) x) *
    ((ContinuousMap.toLp 2 (restHaar N (n+1)) ℝ (coreMap f)) x) = _
  rw [hx1,hx2]
  rfl

omit [Fact (2 ≤ N)] in
theorem waveLp_norm_sq (f : RestState N (n+1)) :
    ‖waveLp f‖^2 = ∫ x, (f.wave x)^2 ∂restHaar N (n+1) := by
  unfold waveLp
  rw [← real_inner_self_eq_norm_sq,ContinuousMap.inner_toLp]
  simp [coreMap,pow_two]

theorem potentialInclusion_norm_sq (M : LocalModel N n r k) (J : ℝ) (hJ : 0 ≤ J)
    (f : RestState N (n+1)) :
    ‖potentialInclusion M J (coreInclusion f)‖^2 =
      ∫ x, fullPotential M J x * (f.wave x)^2 ∂restHaar N (n+1) := by
  change ‖rootMultiplier M J (waveLp f)‖^2 = _
  rw [rootMultiplier_core,← real_inner_self_eq_norm_sq,ContinuousMap.inner_toLp]
  apply integral_congr_ae
  filter_upwards with x
  change (Real.sqrt (fullPotential M J x)*f.wave x) *
    (Real.sqrt (fullPotential M J x)*f.wave x) = _
  rw [show (Real.sqrt (fullPotential M J x)*f.wave x) *
    (Real.sqrt (fullPotential M J x)*f.wave x) =
    (Real.sqrt (fullPotential M J x))^2*(f.wave x)^2 by ring,
    Real.sq_sqrt (fullPotential_nonneg M J hJ x)]

def fullShiftResolvent (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 < κ) :
    WaveHilbert N (n+1) →L[ℝ] WaveHilbert N (n+1) :=
  formResolvent graphInclusion (potentialInclusion M J) κ hκ

theorem fullShiftResolvent_inj (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 < κ) :
    Function.Injective (fullShiftResolvent M κ J hκ) :=
  formResolvent_injective _ _ _ _ graphInclusion_injective graphInclusion_dense

theorem fullShiftResolvent_compact (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 < κ) :
    IsCompactOperator (fullShiftResolvent M κ J hκ) :=
  formResolvent_compact _ _ _ _ (graphInclusion_compact (by have h : 2 ≤ N := Fact.out; omega))

theorem fullShiftResolvent_dense (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 < κ) :
    DenseRange (fullShiftResolvent M κ J hκ) :=
  formResolvent_dense _ _ _ _ graphInclusion_injective graphInclusion_dense

def fullHamiltonian (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 < κ) :
    WaveHilbert N (n+1) →ₗ.[ℝ] WaveHilbert N (n+1) :=
  inverseShift (fullShiftResolvent M κ J hκ) (fullShiftResolvent_inj M κ J hκ) κ

theorem fullHamiltonian_selfAdjoint (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 < κ) :
    IsSelfAdjoint (fullHamiltonian M κ J hκ) :=
  inverseShift_selfAdjoint _ _ _ (formResolvent_symmetric _ _ _ _)

theorem fullHamiltonian_closed (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 < κ) :
    (fullHamiltonian M κ J hκ).IsClosed :=
  (fullHamiltonian_selfAdjoint M κ J hκ).isClosed

def Harg (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 < κ) (z : WaveHilbert N (n+1)) :
    (fullHamiltonian M κ J hκ).domain :=
  inverseShift_arg _ _ _ z

theorem fullHamiltonian_resolvent (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 < κ)
    (z : WaveHilbert N (n+1)) :
    fullHamiltonian M κ J hκ (Harg M κ J hκ z) + κ • fullShiftResolvent M κ J hκ z = z := by
  change inverseShift _ _ _ (inverseShift_arg _ _ _ z) + κ • fullShiftResolvent M κ J hκ z = z
  rw [inverseShift_apply,sub_add_cancel]

def fullClosedForm (M : LocalModel N n r k) (κ J : ℝ) (x y : closedGraph N (n+1)) : ℝ :=
  shiftedBilin (potentialInclusion M J) κ x y - κ * inner ℝ (graphInclusion x) (graphInclusion y)

theorem fullClosedForm_nonneg (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 ≤ κ)
    (x : closedGraph N (n+1)) : 0 ≤ fullClosedForm M κ J x x := by
  have hn : ‖graphInclusion x‖ ≤ ‖x‖ := graphProj_norm_le none x.val
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn
  rw [fullClosedForm,shiftedBilin_apply,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  nlinarith [mul_le_mul_of_nonneg_left hsq hκ,sq_nonneg ‖potentialInclusion M J x‖]

theorem fullClosedForm_core (M : LocalModel N n r k) (κ J : ℝ) (hJ : 0 ≤ J) (f : FullState N n) :
    fullClosedForm M κ J (coreInclusion (fullToCore f)) (coreInclusion (fullToCore f)) =
      fullEnergy M κ J f := by
  rw [fullClosedForm,shiftedBilin_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,potentialInclusion_norm_sq M J hJ,graphInclusion_core,waveLp_norm_sq]
  change κ*‖graphVector (fullToCore f)‖^2 + _ - _ = _
  rw [graphVector_norm_sq]
  rw [← fullEnergy_core M κ J f]
  ring

theorem fullClosedForm_resolvent (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 < κ)
    (z : WaveHilbert N (n+1)) (v : closedGraph N (n+1)) :
    fullClosedForm M κ J (weakSolve graphInclusion (potentialInclusion M J) κ hκ z) v =
      inner ℝ (fullHamiltonian M κ J hκ (Harg M κ J hκ z)) (graphInclusion v) := by
  rw [fullClosedForm,weakSolve_spec]
  change inner ℝ z (graphInclusion v) - κ * inner ℝ (fullShiftResolvent M κ J hκ z) (graphInclusion v) = _
  have hh : fullHamiltonian M κ J hκ (Harg M κ J hκ z) = z-κ • fullShiftResolvent M κ J hκ z :=
    inverseShift_apply _ _ _ z
  rw [hh,inner_sub_left,real_inner_smul_left]

theorem fullHamiltonian_nonneg (M : LocalModel N n r k) (κ J : ℝ) (hκ : 0 < κ)
    (x : (fullHamiltonian M κ J hκ).domain) :
    0 ≤ inner ℝ (fullHamiltonian M κ J hκ x) (x.val) := by
  obtain ⟨z,hz⟩ := x.property
  have he : x = Harg M κ J hκ z := Subtype.ext hz.symm
  rw [he]
  change 0 ≤ inner ℝ (fullHamiltonian M κ J hκ (Harg M κ J hκ z))
    (graphInclusion (weakSolve graphInclusion (potentialInclusion M J) κ hκ z))
  rw [← fullClosedForm_resolvent M κ J hκ]
  exact fullClosedForm_nonneg M κ J hκ.le _

theorem fullClosedForm_cont (M : LocalModel N n r k) (κ J : ℝ) :
    Continuous (fun x => fullClosedForm M κ J x x) :=
  (((shiftedBilin (potentialInclusion M J) κ).continuous₂.comp (continuous_id.prodMk continuous_id)).sub
        (continuous_const.mul (graphInclusion.continuous.inner graphInclusion.continuous)))

end SUNRigidity
end YMMassGap
