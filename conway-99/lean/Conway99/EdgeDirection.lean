module

public import Conway99.EdgeGap
public import Conway99.DartSquares

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

def edgeDirection (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    Matrix V V ℚ →ₗ[ℚ] (V → ℚ) := columnDefect G x - columnDefect G y

def edgeRest (c : Corners G) (x y : V) : Submodule ℚ (Matrix V V ℚ) :=
  primitive c ⊓ LinearMap.ker (edgeDirection G x y)

def EdgeRecovery : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∃ (c : Corners G) (T : Face G),
      edgeRest c (c.x T) (c.y T) = ⊥

lemma defect_pair (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ squareSpace G) (x y : V) :
    columnDefect G x Y y + columnDefect G y Y x = Y x y := by
  have s : Opposed G Y := p.1
  have l : shift G Y = 0 := p.2.2
  have t := congrArg (fun M => M x y) l
  rw [shift_apply,Matrix.add_apply,Matrix.add_apply,Matrix.zero_apply] at t
  rw [defect_apply h p.2,defect_apply h p.2,symm_adj s.symm x y,s.symm.apply x y]
  linarith

lemma defect_side (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ squareSpace G) (e : G.Adj x y) :
    columnDefect G x Y y = -(Y * G.adjMatrix ℚ) x y / 7 := by
  have s : Opposed G Y := p.1
  rw [defect_apply h p.2,symm_adj s.symm x y,s.edge e.symm]
  ring

lemma direction_triangle (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ primitive c) (T : Face G) :
    let D := edgeDirection G (c.x T) (c.y T) Y
    D (c.x T) = D (c.y T) ∧ D (c.x T) = D (c.z T) := by
  obtain ⟨a,b,d⟩ := c.sides T
  have t : curl c Y = 0 := p.2
  have u := congrFun t T
  change (Y * G.adjMatrix ℚ) (c.x T) (c.y T) + (Y * G.adjMatrix ℚ) (c.y T) (c.z T) +
    (Y * G.adjMatrix ℚ) (c.z T) (c.x T) = 0 at u
  simp only [edgeDirection,LinearMap.sub_apply,Pi.sub_apply,defect_zero h p.1,
    defect_side h p.1 a,defect_side h p.1 a.symm,defect_side h p.1 b,defect_side h p.1 d,
    square_skew p.1 a]
  constructor <;> linarith [square_skew p.1 b]

lemma direction_range (h : G.IsSRGWith 99 14 1 2) (c : Corners G) (x y : V) :
    (primitive c).map (edgeDirection G x y) ≤ eigenspaceF G := by
  rw [← range_projF_eq_eigenspaceF h]
  rintro _ ⟨Y,_,rfl⟩
  apply Submodule.sub_mem
  · exact ⟨Y.col x,rfl⟩
  exact ⟨Y.col y,rfl⟩

lemma direction_swap (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ squareSpace G)
    (q : circuit G x y v u) :
    edgeDirection G x y Y u - edgeDirection G x y Y v =
    -(edgeDirection G u v Y x - edgeDirection G u v Y y) := by
  have s : Opposed G Y := p.1
  simp only [edgeDirection,LinearMap.sub_apply,Pi.sub_apply]
  have i := defect_pair h p x u
  have j := defect_pair h p x v
  have k := defect_pair h p y u
  have l := defect_pair h p y v
  rw [s.edge q.2.2.2.2.2.symm] at i
  rw [s.edge q.2.2.2.1] at l
  linarith [s.square q]

lemma rest_column (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ edgeRest c x y) :
    Y.col x - Y.col y ∈ eigenspaceE G := by
  rw [mem_eigenspaceE_iff]
  have t : edgeDirection G x y Y = 0 := p.2
  funext i
  have u := congrFun t i
  simp only [edgeDirection,LinearMap.sub_apply,Pi.sub_apply,defect_apply h p.1.1.2,
    Pi.zero_apply] at u
  rw [mulVec_sub,Pi.sub_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  change (G.adjMatrix ℚ * Y) i x - (G.adjMatrix ℚ * Y) i y = 3 * (Y i x - Y i y)
  linarith

lemma direction_rank (h : G.IsSRGWith 99 14 1 2) (c : Corners G) (T : Face G) :
    Module.finrank ℚ ((primitive c).map (edgeDirection G (c.x T) (c.y T))) ≤ 42 := by
  obtain ⟨a,b,d⟩ := c.sides T
  let ev (i : V) : (V → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun f => f i, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  let S := eigenspaceF G ⊓ LinearMap.ker (ev (c.x T) - ev (c.y T))
  have f (i : V) : (projF G).col i ∈ eigenspaceF G := by
    rw [← range_projF_eq_eigenspaceF h]
    exact ⟨Pi.single i 1,Matrix.mulVec_single_one _ _⟩
  have t : S < eigenspaceF G := by
    refine lt_of_le_not_ge inf_le_left fun k => ?_
    have j : (projF G) (c.x T) (c.x T) - (projF G) (c.y T) (c.x T) = 0 :=
      (k (f (c.x T))).2
    norm_num [projF,Matrix.one_apply,a.ne.symm,onesMatrix,
      _root_.SimpleGraph.adjMatrix_apply,a.symm] at j
  have u : (primitive c).map (edgeDirection G (c.x T) (c.y T)) < S := by
    refine lt_of_le_not_ge (le_inf (direction_range h c _ _) ?_) ?_
    · rintro _ ⟨Y,p,rfl⟩
      exact sub_eq_zero.mpr (direction_triangle h p T).1
    intro k
    have z : (projF G).col (c.z T) ∈ S := by
      refine ⟨f _,?_⟩
      change (projF G) (c.x T) (c.z T) - (projF G) (c.y T) (c.z T) = 0
      norm_num [projF,Matrix.one_apply,b.ne,d.ne,onesMatrix,
        _root_.SimpleGraph.adjMatrix_apply,b,d]
    obtain ⟨Y,p,q⟩ := k z
    have v := (direction_triangle h p T).2
    rw [q] at v
    norm_num [projF,Matrix.one_apply,b.ne,onesMatrix,
      _root_.SimpleGraph.adjMatrix_apply,b] at v
  have i := Submodule.finrank_lt_finrank_of_lt t
  have j := Submodule.finrank_lt_finrank_of_lt u
  rw [finrank_eigenspaceF h] at i
  omega

theorem edge_rest_bounds (h : G.IsSRGWith 99 14 1 2) (c : Corners G) (T : Face G) :
    15 ≤ Module.finrank ℚ (edgeRest c (c.x T) (c.y T)) ∧
    Module.finrank ℚ (squareSpace G) ≤ Module.finrank ℚ (edgeRest c (c.x T) (c.y T)) + 273 := by
  have d := direction_rank h c T
  have r := restrict_rank (primitive c) (edgeDirection G (c.x T) (c.y T))
  have p := primitive_exact h c
  have l := (edge_gap_bounds h).2.2.2
  unfold edgeRest
  omega

theorem edge_recovery_test (u : EdgeRecovery) : Transport.nonexistence := by
  intro g
  obtain ⟨H,d,h⟩ := conway99Problem_iff_exists_isSRGWith.mp g
  obtain ⟨c,T,z⟩ := u H h
  have r := (edge_rest_bounds h c T).1
  rw [z,finrank_bot] at r
  omega

end Conway99.Correspondence
