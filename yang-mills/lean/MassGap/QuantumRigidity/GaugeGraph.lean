module

public import MassGap.QuantumRigidity.GaugeAction

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
open scoped BigOperators ENNReal Matrix Matrix.Norms.Frobenius
open MeasureTheory Set Real Topology Filter
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
namespace YMMassGap
namespace SUNRigidity
variable {N n : ℕ}

theorem linkTransform_preserving (a b : RestCfg N n) :
    MeasurePreserving (linkTransform a b) (restHaar N n) (restHaar N n) :=
  (measurePreserving_mul_right _ b).comp (measurePreserving_mul_left _ a)

def waveTransform (a b : RestCfg N n) : WaveHilbert N n →ₗᵢ[ℝ] WaveHilbert N n :=
  Lp.compMeasurePreservingₗᵢ ℝ (linkTransform a b) (linkTransform_preserving a b)

theorem waveTransform_core (a b : RestCfg N n) (f : C(RestCfg N n,ℝ)) :
    waveTransform a b (ContinuousMap.toLp 2 (restHaar N n) ℝ f) =
      ContinuousMap.toLp 2 (restHaar N n) ℝ ⟨f ∘ linkTransform a b,f.continuous.comp (linkTransform_cont a b)⟩ := by
  apply Lp.ext
  have h := Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 (restHaar N n) ℝ f) (linkTransform_preserving a b)
  have h1 := (linkTransform_preserving a b).quasiMeasurePreserving.ae_eq_comp
    (f.coeFn_toLp (p := 2) (𝕜 := ℝ) (restHaar N n))
  have h2 := (⟨f ∘ linkTransform a b,f.continuous.comp (linkTransform_cont a b)⟩ : C(RestCfg N n,ℝ)).coeFn_toLp
    (p := 2) (𝕜 := ℝ) (restHaar N n)
  exact h.trans (h1.trans h2.symm)

theorem waveTransform_inverse (a b : RestCfg N n) (x : WaveHilbert N n) :
    waveTransform a⁻¹ b⁻¹ (waveTransform a b x) = x := by
  change Lp.compMeasurePreserving _ (linkTransform_preserving a⁻¹ b⁻¹)
    (Lp.compMeasurePreserving _ (linkTransform_preserving a b) x) = x
  rw [← Lp.compMeasurePreserving_comp_apply]
  have heq : linkTransform a b ∘ linkTransform a⁻¹ b⁻¹ = id := by
    funext x
    dsimp [linkTransform,Function.comp_def]
    group
  simp [heq]

def graphTransform (a b : RestCfg N n) : GraphAmbient N n →L[ℝ] GraphAmbient N n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : GraphAxis N n => WaveHilbert N n)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : GraphAxis N n => match i with
      | none => (waveTransform a b).toContinuousLinearMap.comp (graphProj none)
      | some (e,i) => ∑ j : Axis N,
        (inner ℝ (sunLieBasis N j) (adjointLie (a e) (sunLieBasis N i))) •
          ((waveTransform a b).toContinuousLinearMap.comp (graphProj (some (e,j)))))

theorem graphTransform_wave (a b : RestCfg N n) (x : GraphAmbient N n) :
    graphProj none (graphTransform a b x) = waveTransform a b (graphProj none x) := rfl

theorem graphTransform_grad (a b : RestCfg N n) (x : GraphAmbient N n) (e : Fin n) (i : Axis N) :
    graphProj (some (e,i)) (graphTransform a b x) =
      ∑ j : Axis N, (inner ℝ (sunLieBasis N j) (adjointLie (a e) (sunLieBasis N i))) •
        waveTransform a b (graphProj (some (e,j)) x) := by
  change (∑ j : Axis N, (inner ℝ (sunLieBasis N j) (adjointLie (a e) (sunLieBasis N i))) •
    ((waveTransform a b).toContinuousLinearMap.comp (graphProj (some (e,j))))) x = _
  rw [sum_apply]
  rfl

theorem graphTransform_core (hN : 0 < N) (a b : RestCfg N n) (f : RestState N n) :
    graphTransform a b (graphVector f) = graphVector (transformState hN a b f) := by
  apply PiLp.ext
  intro o
  cases o with
  | none =>
    change graphProj none (graphTransform a b (graphVector f)) = waveLp (transformState hN a b f)
    rw [graphTransform_wave]
    change waveTransform a b (ContinuousMap.toLp 2 (restHaar N n) ℝ (coreMap f)) = _
    exact waveTransform_core a b (coreMap f)
  | some ei =>
    obtain ⟨e,i⟩ := ei
    change graphProj (some (e,i)) (graphTransform a b (graphVector f)) = gradLp (transformState hN a b f) e i
    rw [graphTransform_grad]
    let F (j : Axis N) : C(RestCfg N n,ℝ) :=
      ⟨f.grad e j ∘ linkTransform a b,(f.grad_cont e j).comp (linkTransform_cont a b)⟩
    have hh (j : Axis N) : waveTransform a b (graphProj (some (e,j)) (graphVector f)) =
      ContinuousMap.toLp 2 (restHaar N n) ℝ (F j) :=
      waveTransform_core a b ⟨f.grad e j,f.grad_cont e j⟩
    simp_rw [hh,← map_smul,← map_sum]
    congr 1
    ext x
    simp only [sum_apply,smul_apply,smul_eq_mul,F,ContinuousMap.coe_mk]
    rfl

theorem graphTransform_mem (hN : 0 < N) (a b : RestCfg N n) (x : closedGraph N n) :
    graphTransform a b x.val ∈ closedGraph N n := by
  let S : Set (GraphAmbient N n) := (graphTransform a b) ⁻¹' (closedGraph N n : Set (GraphAmbient N n))
  have hS : IsClosed S := (Submodule.isClosed_topologicalClosure (coreGraph N n)).preimage (graphTransform a b).continuous
  have hh : (coreGraph N n : Set (GraphAmbient N n)) ⊆ S := by
    rintro _ ⟨f,rfl⟩
    change graphTransform a b (graphVector f) ∈ closedGraph N n
    rw [graphTransform_core hN]
    exact graphVector_mem _
  exact closure_minimal hh hS x.property

def closedTransform (hN : 0 < N) (a b : RestCfg N n) :
    closedGraph N n →L[ℝ] closedGraph N n :=
  (graphTransform a b).restrict (fun x hx => graphTransform_mem hN a b ⟨x,hx⟩)

theorem closedTransform_core (hN : 0 < N) (a b : RestCfg N n) (f : RestState N n) :
    closedTransform hN a b (coreInclusion f) = coreInclusion (transformState hN a b f) :=
  Subtype.ext (graphTransform_core hN a b f)

theorem closedTransform_wave (hN : 0 < N) (a b : RestCfg N n) (x : closedGraph N n) :
    graphInclusion (closedTransform hN a b x) = waveTransform a b (graphInclusion x) :=
  graphTransform_wave a b x.val

theorem transformState_axisEnergy (hN : 0 < N) (a b : RestCfg N (n+1)) (f : RestState N (n+1)) :
    cfgAxisEnergy (transformState hN a b f).grad = cfgAxisEnergy f.grad := by
  rw [cfgAxisEnergy_integral,cfgAxisEnergy_integral]
  simp_rw [transformState_grad_sum]
  exact linkTransform_integral a b (fun x => ∑ e, ∑ i, (f.grad e i x)^2)

theorem closedTransform_norm (hN : 0 < N) (a b : RestCfg N (n+1)) (x : closedGraph N (n+1)) :
    ‖closedTransform hN a b x‖ = ‖x‖ := by
  apply (coreInclusion_dense (N := N) (n := n)).induction_on
    (p := fun y => ‖closedTransform hN a b y‖ = ‖y‖) x
  · exact isClosed_eq (closedTransform hN a b).continuous.norm continuous_norm
  · intro f
    rw [closedTransform_core]
    change ‖graphVector (transformState hN a b f)‖ = ‖graphVector f‖
    have heq : ‖graphVector (transformState hN a b f)‖^2 = ‖graphVector f‖^2 := by
      rw [graphVector_norm_sq,graphVector_norm_sq,transformState_mass,transformState_axisEnergy]
    nlinarith [norm_nonneg (graphVector (transformState hN a b f)),norm_nonneg (graphVector f)]

end SUNRigidity
end YMMassGap
