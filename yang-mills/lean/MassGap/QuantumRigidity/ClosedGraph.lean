module

public import MassGap.QuantumRigidity.CoreDensity
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
open scoped BigOperators Matrix Matrix.Norms.Frobenius ENNReal
open MeasureTheory Set Real Topology Filter
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
namespace YMMassGap
namespace SUNRigidity
variable {N n : ℕ}

abbrev WaveHilbert (N n : ℕ) := Lp ℝ 2 (restHaar N n)
abbrev GraphAxis (N n : ℕ) := Option (Fin n × Axis N)
abbrev GraphAmbient (N n : ℕ) := PiLp 2 (fun _ : GraphAxis N n => WaveHilbert N n)

def gradLp (f : RestState N n) (e : Fin n) (i : Axis N) : WaveHilbert N n :=
  ContinuousMap.toLp 2 (restHaar N n) ℝ ⟨f.grad e i, f.grad_cont e i⟩

def waveLp (f : RestState N n) : WaveHilbert N n :=
  ContinuousMap.toLp 2 (restHaar N n) ℝ (coreMap f)

def graphVector (f : RestState N n) : GraphAmbient N n :=
  WithLp.toLp 2 (fun a : GraphAxis N n => match a with
    | none => waveLp f
    | some (e,i) => gradLp f e i)

theorem graphVector_zero : graphVector (restConst (N := N) (n := n) 0) = 0 := by
  apply PiLp.ext
  intro a
  cases a with
  | none => change waveLp (restConst 0) = 0; exact map_zero _
  | some p => change gradLp (restConst 0) p.1 p.2 = 0; exact map_zero _

theorem graphVector_add (f g : RestState N n) :
    graphVector (restAdd f g) = graphVector f + graphVector g := by
  apply PiLp.ext
  intro a
  cases a with
  | none => change waveLp (restAdd f g) = waveLp f + waveLp g; exact map_add (ContinuousMap.toLp 2 (restHaar N n) ℝ) (coreMap f) (coreMap g)
  | some p => change gradLp (restAdd f g) p.1 p.2 = gradLp f p.1 p.2 + gradLp g p.1 p.2
              exact map_add (ContinuousMap.toLp 2 (restHaar N n) ℝ) ⟨f.grad p.1 p.2,f.grad_cont p.1 p.2⟩ ⟨g.grad p.1 p.2,g.grad_cont p.1 p.2⟩

theorem graphVector_smul (c : ℝ) (f : RestState N n) :
    graphVector (restSMul c f) = c • graphVector f := by
  apply PiLp.ext
  intro a
  cases a with
  | none => change waveLp (restSMul c f) = c • waveLp f; exact map_smul (ContinuousMap.toLp 2 (restHaar N n) ℝ) c (coreMap f)
  | some p => change gradLp (restSMul c f) p.1 p.2 = c • gradLp f p.1 p.2
              exact map_smul (ContinuousMap.toLp 2 (restHaar N n) ℝ) c ⟨f.grad p.1 p.2,f.grad_cont p.1 p.2⟩

def coreGraph (N n : ℕ) : Submodule ℝ (GraphAmbient N n) where
  carrier := Set.range graphVector
  zero_mem' := ⟨restConst 0,graphVector_zero⟩
  add_mem' := by rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩; exact ⟨restAdd f g,graphVector_add f g⟩
  smul_mem' := by intro c; rintro _ ⟨f,rfl⟩; exact ⟨restSMul c f,graphVector_smul c f⟩

def closedGraph (N n : ℕ) : Submodule ℝ (GraphAmbient N n) :=
  (coreGraph N n).topologicalClosure

instance closedGraph_complete : CompleteSpace (closedGraph N n) := by
  have : IsClosed (closedGraph N n : Set (GraphAmbient N n)) :=
    Submodule.isClosed_topologicalClosure _
  exact IsClosed.completeSpace_coe

def graphProj (a : GraphAxis N n) : GraphAmbient N n →L[ℝ] WaveHilbert N n :=
  PiLp.proj 2 _ a

def graphInclusion : closedGraph N n →L[ℝ] WaveHilbert N n :=
  (graphProj none).comp (closedGraph N n).subtypeL

theorem graphVector_mem (f : RestState N n) : graphVector f ∈ closedGraph N n :=
  (coreGraph N n).le_topologicalClosure ⟨f,rfl⟩

def coreInclusion (f : RestState N n) : closedGraph N n :=
  ⟨graphVector f,graphVector_mem f⟩

theorem graphInclusion_core (f : RestState N n) : graphInclusion (coreInclusion f) = waveLp f := rfl

theorem graphInclusion_dense [Fact (2 ≤ N)] : DenseRange (graphInclusion (N := N) (n := n)) :=
  (coreLp_dense (N := N) (n := n)).mono (by rintro _ ⟨f,rfl⟩; exact ⟨coreInclusion f,rfl⟩)

theorem inner_grad_wave (f g : RestState N (n+1)) (e : Fin (n+1)) (i : Axis N) :
    inner ℝ (gradLp f e i) (waveLp g) = -inner ℝ (waveLp f) (gradLp g e i) := by
  unfold gradLp waveLp
  rw [ContinuousMap.inner_toLp,ContinuousMap.inner_toLp]
  simp only [coreMap, ContinuousMap.coe_mk,starRingEnd_apply,star_trivial]
  simp_rw [mul_comm (g.wave _),mul_comm (g.grad e i _)]
  exact rest_ibp f g e i

theorem graph_closed_ibp (x : closedGraph N (n+1)) (g : RestState N (n+1))
    (e : Fin (n+1)) (i : Axis N) :
    inner ℝ (graphProj (some (e,i)) x.val) (waveLp g) =
      -inner ℝ (graphProj none x.val) (gradLp g e i) := by
  let S : Set (GraphAmbient N (n+1)) :=
    {v | inner ℝ (graphProj (some (e,i)) v) (waveLp g) =
      -inner ℝ (graphProj none v) (gradLp g e i)}
  have hS : IsClosed S := isClosed_eq
    ((graphProj _).continuous.inner continuous_const)
    (((graphProj _).continuous.inner continuous_const).neg)
  have hc : (coreGraph N (n+1) : Set (GraphAmbient N (n+1))) ⊆ S := by
    rintro _ ⟨f,rfl⟩
    exact inner_grad_wave f g e i
  exact closure_minimal hc hS x.property

theorem graphInclusion_zero [Fact (2 ≤ N)] (x : closedGraph N (n+1))
    (hx : graphInclusion x = 0) : x = 0 := by
  apply Subtype.ext
  apply PiLp.ext
  intro a
  cases a with
  | none => exact hx
  | some p =>
    let v := graphProj (some p) x.val
    have hh (g : RestState N (n+1)) : inner ℝ v (coreLp g) = 0 := by
      have h := graph_closed_ibp x g p.1 p.2
      change graphProj none x.val = 0 at hx
      rw [hx] at h
      simp at h
      exact h
    have hz : inner ℝ v v = 0 :=
      (coreLp_dense (N := N) (n := n+1)).induction_on (p := fun w => inner ℝ v w = 0) v
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hh
    exact inner_self_eq_zero.mp hz

theorem graphInclusion_injective [Fact (2 ≤ N)] :
    Function.Injective (graphInclusion (N := N) (n := n+1)) := by
  intro x y h
  have hz : graphInclusion (x-y) = 0 := by rw [map_sub,h,sub_self]
  exact sub_eq_zero.mp (graphInclusion_zero (x-y) hz)

private theorem norm_toLp_sq (f : C(RestCfg N n, ℝ)) :
    ‖ContinuousMap.toLp 2 (restHaar N n) ℝ f‖^2 = ∫ u, (f u)^2 ∂restHaar N n := by
  rw [← real_inner_self_eq_norm_sq,ContinuousMap.inner_toLp]
  simp [pow_two]

theorem graphVector_norm_sq (f : RestState N (n+1)) :
    ‖graphVector f‖^2 = (∫ x, (f.wave x)^2 ∂restHaar N (n+1)) + cfgAxisEnergy f.grad := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option,Fintype.sum_prod_type]
  change ‖waveLp f‖^2 + ∑ e, ∑ i, ‖gradLp f e i‖^2 = _
  unfold waveLp gradLp cfgAxisEnergy cfgLinkEnergy
  simp_rw [norm_toLp_sq]
  rfl

theorem waveLp_eq_cfgLp (f : RestState N n) : waveLp f = cfgLp (coreMap f) := rfl

theorem graph_core_unit (f : RestState N (n+1)) (h : ‖graphVector f‖ ≤ 1) :
    waveLp f ∈ cfgGraphBall N n := by
  have hh := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr h
  rw [graphVector_norm_sq] at hh
  refine ⟨f,?_,?_,(waveLp_eq_cfgLp f).symm⟩
  · linarith [cfgAxisEnergy_nonneg f.grad]
  · linarith [integral_nonneg (μ := restHaar N (n+1)) fun x => sq_nonneg (f.wave x)]

theorem graphProj_norm_le (a : GraphAxis N n) (x : GraphAmbient N n) :
    ‖graphProj a x‖ ≤ ‖x‖ := PiLp.norm_apply_le x a

theorem graphInclusion_half_mem_closure (x : closedGraph N (n+1)) (hx : ‖x‖ ≤ 1) :
    (1/2:ℝ) • graphInclusion x ∈ closure (cfgGraphBall N n) := by
  let y : GraphAmbient N (n+1) := (1/2:ℝ) • x.val
  have hy : y ∈ closedGraph N (n+1) := (closedGraph N (n+1)).smul_mem _ x.property
  have hn : ‖y‖ ≤ 1/2 := by
    dsimp [y]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    change (1/2:ℝ)*‖x‖ ≤ 1/2
    linarith
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hyc : y ∈ closure (coreGraph N (n+1) : Set (GraphAmbient N (n+1))) := hy
  obtain ⟨z,hz,hd⟩ := Metric.mem_closure_iff.mp hyc (min ε (1/2)) (lt_min hε (by norm_num))
  obtain ⟨f,rfl⟩ := hz
  have hnorm : ‖graphVector f‖ ≤ 1 := by
    have hh := norm_sub_norm_le (graphVector f) y
    rw [← dist_eq_norm,dist_comm] at hh
    linarith [hd.trans_le (min_le_right ε (1/2))]
  refine ⟨waveLp f,graph_core_unit f hnorm,?_⟩
  have hproj := graphProj_norm_le (N := N) (n := n+1) none (y-graphVector f)
  rw [map_sub] at hproj
  change ‖(1/2:ℝ) • graphInclusion x-waveLp f‖ ≤ ‖y-graphVector f‖ at hproj
  rw [← dist_eq_norm,← dist_eq_norm] at hproj
  exact hproj.trans_lt (hd.trans_le (min_le_left _ _))

theorem graphInclusion_compact (hN : 0 < N) :
    IsCompactOperator (graphInclusion (N := N) (n := n+1)) := by
  have hc : IsCompact (closure (cfgGraphBall N n)) :=
    isCompact_iff_totallyBounded_isComplete.mpr
      ⟨(cfgGraphBall_totallyBounded hN).closure,isClosed_closure.isComplete⟩
  change IsCompactOperator ((graphInclusion (N := N) (n := n+1)).toLinearMap)
  rw [isCompactOperator_iff_image_closedBall_subset_compact
    (graphInclusion (N := N) (n := n+1)).toLinearMap zero_lt_one]
  refine ⟨(fun z : WaveHilbert N (n+1) => (2:ℝ) • z) '' closure (cfgGraphBall N n),
    hc.image (continuous_id.const_smul (2:ℝ)),?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right] at hx
  refine ⟨(1/2:ℝ) • graphInclusion x,graphInclusion_half_mem_closure x hx,?_⟩
  change (2:ℝ) • ((1/2:ℝ) • graphInclusion x) = graphInclusion x
  rw [smul_smul]
  norm_num

end SUNRigidity
end YMMassGap
