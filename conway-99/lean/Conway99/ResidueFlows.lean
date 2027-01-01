module

public import Conway99.ResidueTurns

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest Transport

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

local notation "𝔽" => ZMod 7

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "E₇" => residuePlus G
local notation "F₇" => residueMinus G
local notation "P₇" => residueForms (residuePlus G) (residueMinus G)
local notation "T₇" => residueKernel G

variable {X : Matrix V V 𝔽} {x y u v : V}

local notation "S₇" => PrismRank.seidel G
local notation "A₇" => G.adjMatrix 𝔽
local notation "H₇" => residueMerged G
local notation "U₇" => residueOverlap G

variable {w : ↥(residueSites G) → 𝔽}

local notation "Y₇" => residueMatrix G w
local notation "C₇" => residueCompatible G
local notation "B₇" => residueObstruction G

variable {W : Matrix V V 𝔽}

local notation "D₇" => Dual 𝔽 (G.edgeSet → 𝔽)

noncomputable def residueFlows (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (((residueWedge (residueOverlap G)).map (residueEdgeMap G)) ⊔
    LinearMap.range (residuePotential G)).dualAnnihilator

local notation "K₇" => residueFlows G

lemma residue_potential_exact (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 (LinearMap.range (residuePotential G)) = 98 := by
  let z : V → 𝔽 := fun _ => 1
  have t : z ∈ LinearMap.ker (residuePotential G) := by
    change residueEdgeMap G (residueGradient G z) = 0
    rw [residue_edge_zero (residue_gradient_skew z)]
    intro i j _
    rw [residueGradient,Matrix.of_apply]
    simp [z]
  have p : 1 ≤ finrank 𝔽 (LinearMap.ker (residuePotential G)) := by
    refine Submodule.one_le_finrank_iff.mpr fun e => ?_
    rw [e,Submodule.mem_bot] at t
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by rw [h.card]; decide : 0 < Fintype.card V)
    exact one_ne_zero (show (1 : 𝔽) = 0 from congrFun t i)
  have c := LinearMap.finrank_range_add_finrank_ker (residuePotential G)
  rw [finrank_pi,h.card] at c
  have b := residue_potential_dimension h
  omega

theorem residue_flows_dimension (h : G.IsSRGWith 99 14 1 2) :
    finrank 𝔽 K₇ = residueEdgeLoss G := by
  let L := (residueWedge U₇).map (residueEdgeMap G)
  let R := LinearMap.range (residuePotential G)
  have a := Submodule.finrank_sup_add_finrank_inf_eq L R
  rw [(residue_edges_disjoint h).eq_bot,finrank_bot,add_zero] at a
  have b := Subspace.finrank_add_finrank_dualAnnihilator_eq (L ⊔ R)
  rw [finrank_pi,← _root_.SimpleGraph.edgeFinset_card] at b
  have c := _root_.SimpleGraph.sum_degrees_eq_twice_card_edges G
  simp only [h.regular.degree_eq,sum_const,card_univ,h.card,smul_eq_mul] at c
  have d : finrank 𝔽 R = 98 := residue_potential_exact h
  change finrank 𝔽 ↥((L ⊔ R).dualAnnihilator) = 595 - finrank 𝔽 L
  omega

def residueArrow (i j : V) : Matrix V V 𝔽 :=
  Matrix.single i j 1 - Matrix.single j i 1

noncomputable def residueFlowMatrix (G : _root_.SimpleGraph V) :
    Dual 𝔽 (G.edgeSet → 𝔽) →ₗ[𝔽] Matrix V V 𝔽 where
  toFun f := Matrix.of fun i j => f (residueEdgeMap G (residueArrow i j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableRel G.Adj] in
lemma residue_flow_skew (f : D₇) : (residueFlowMatrix G f)ᵀ = -residueFlowMatrix G f := by
  ext i j
  have a : residueArrow j i = -residueArrow i j := by simp [residueArrow]
  change f (residueEdgeMap G (residueArrow j i)) = -f (residueEdgeMap G (residueArrow i j))
  rw [a,map_neg,map_neg]

omit [DecidableRel G.Adj] in
lemma residue_flow_edges (f : D₇) ⦃i j : V⦄ (e : ¬ G.Adj i j) :
    residueFlowMatrix G f i j = 0 := by
  have a : (residueArrow i j)ᵀ = -residueArrow i j := by
    simp [residueArrow,transpose_sub,transpose_single]
  change f (residueEdgeMap G (residueArrow i j)) = 0
  rw [(residue_edge_zero a).mpr ?_,map_zero]
  intro k l b
  have d : ¬(i = k ∧ j = l) := by rintro ⟨rfl,rfl⟩; exact e b
  have c : ¬(j = k ∧ i = l) := by rintro ⟨rfl,rfl⟩; exact e b.symm
  simp [residueArrow,d,c]

omit [DecidableRel G.Adj] in
lemma residue_flow_eval (f : D₇) (a b : V → 𝔽) :
    a ⬝ᵥ (residueFlowMatrix G f *ᵥ b) =
      f (residueEdgeMap G (vecMulVec a b - vecMulVec b a)) := by
  have e : vecMulVec a b - vecMulVec b a =
      ∑ i, ∑ j, (a i * b j) • residueArrow i j := by
    ext k l
    have d (i : V) : (∑ j, if i = k then if j = l then a i * b j else 0 else 0) =
        if i = k then a i * b l else 0 := by
      by_cases n : i = k <;> simp [n]
    simp only [Matrix.sub_apply,vecMulVec_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      residueArrow,Matrix.single_apply,mul_sub,sum_sub_distrib,mul_ite,mul_zero,mul_one,
      ite_and,d,sum_ite_eq',mem_univ,ite_true]
    ring
  rw [e,← residue_read_product]
  simp only [map_sum,map_smul,smul_eq_mul]
  rfl

omit [DecidableEq V] in
lemma residue_potential_eval (v : V → 𝔽) :
    residueEdgeMap G (vecMulVec v (fun _ => 1) - vecMulVec (fun _ => 1) v) =
      residuePotential G v := by
  let Z := vecMulVec v (fun _ => (1 : 𝔽)) - vecMulVec (fun _ => 1) v
  have a : Zᵀ = -Z := by
    unfold Z
    rw [transpose_sub,transpose_vecMulVec,transpose_vecMulVec,neg_sub]
  have s : (Z - residueGradient G v)ᵀ = -(Z - residueGradient G v) := by
    rw [transpose_sub,a,residue_gradient_skew]
    abel
  change residueEdgeMap G Z = residueEdgeMap G (residueGradient G v)
  rw [← sub_eq_zero,← map_sub,residue_edge_zero s]
  intro i j e
  simp [Z,residueGradient,e,vecMulVec_apply]

lemma residue_flow_load {f : D₇} (p : f ∈ K₇) : residueLoad (residueFlowMatrix G f) = 0 := by
  funext i
  have e := residue_flow_eval f (Pi.single i 1) (fun _ => 1)
  have m : residuePotential G (Pi.single i 1) ∈
      ((residueWedge U₇).map (residueEdgeMap G) ⊔ LinearMap.range (residuePotential G)) :=
    Submodule.mem_sup_right ⟨_,rfl⟩
  have t := (Submodule.mem_dualAnnihilator f).mp p _ m
  rw [residue_potential_eval,t,single_dotProduct,one_mul] at e
  simpa only [residueLoad,Matrix.mulVec,dotProduct,mul_one,Pi.zero_apply] using e

lemma residue_flow_sandwich {f : D₇} (h : G.IsSRGWith 99 14 1 2) (p : f ∈ K₇) :
    S₇ * residueFlowMatrix G f * S₇ = 0 := by
  ext i j
  let a := (S₇).col i
  let b := (S₇).col j
  have d : vecMulVec a b - vecMulVec b a ∈ residueWedge U₇ := by
    refine ⟨by rw [transpose_sub,transpose_vecMulVec,transpose_vecMulVec,neg_sub],?_⟩
    intro k
    have e : (fun l => (vecMulVec a b - vecMulVec b a) l k) =
        b k • a - a k • b := by funext l; simp [mul_comm,vecMulVec_apply]
    rw [e]
    exact (U₇).sub_mem ((U₇).smul_mem _ (residue_seidel_column h i))
      ((U₇).smul_mem _ (residue_seidel_column h j))
  have e : residueEdgeMap G (vecMulVec a b - vecMulVec b a) ∈
      ((residueWedge U₇).map (residueEdgeMap G) ⊔ LinearMap.range (residuePotential G)) :=
    Submodule.mem_sup_left ⟨_,d,rfl⟩
  have t := (Submodule.mem_dualAnnihilator f).mp p _ e
  rw [← residue_flow_eval] at t
  have a' : S₇ i = a := by
    funext k
    exact (congrArg (fun M => M i k) (PrismRank.seidel_symm G)).symm
  rw [Matrix.mul_assoc]
  change S₇ i ⬝ᵥ (residueFlowMatrix G f *ᵥ b) = 0
  rw [a']
  exact t

theorem residue_flow_solution {f : D₇} (h : G.IsSRGWith 99 14 1 2) (p : f ∈ K₇) :
    residueChange G (residueFlowMatrix G f) ∈ T₇ :=
  (residue_turn_iff h (residue_flow_skew f) (residue_flow_edges f)).mpr
    ⟨residue_flow_load p,residue_flow_sandwich h p⟩

end Conway99.Correspondence
