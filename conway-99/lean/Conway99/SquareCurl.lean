module

public import Conway99.ShiftTrace
public import Conway99.FaceWeights

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {c : Corners G} {X Y : Matrix V V ℚ} {x y z : V}

def curl (c : Corners G) : Matrix V V ℚ →ₗ[ℚ] (Face G → ℚ) where
  toFun Y L := (Y * G.adjMatrix ℚ) (c.x L) (c.y L) + (Y * G.adjMatrix ℚ) (c.y L) (c.z L) +
    (Y * G.adjMatrix ℚ) (c.z L) (c.x L)
  map_add' X Y := by
    funext L
    simp only [Matrix.add_mul, Matrix.add_apply, Pi.add_apply]
    ring
  map_smul' a X := by
    funext L
    simp only [RingHom.id_apply, Matrix.smul_mul, Matrix.smul_apply, Pi.smul_apply, smul_add]

def primitive (c : Corners G) : Submodule ℚ (Matrix V V ℚ) :=
  squareSpace G ⊓ LinearMap.ker (curl c)

def columnDefect (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    Matrix V V ℚ →ₗ[ℚ] (V → ℚ) where
  toFun Y := (projF G * Y).col x
  map_add' X Y := by rw [Matrix.mul_add]; rfl
  map_smul' a X := by rw [Matrix.mul_smul]; rfl

def rooted (c : Corners G) (x : V) : Submodule ℚ (Matrix V V ℚ) :=
  primitive c ⊓ LinearMap.ker (columnDefect G x)

theorem primitive_dimension (h : G.IsSRGWith 99 14 1 2) (c : Corners G) :
    54 ≤ Module.finrank ℚ (primitive c) := by
  have t := restrict_rank (squareSpace G) (curl c)
  have s := ((squareSpace G).map (curl c)).finrank_le
  rw [Module.finrank_pi, face_count h] at s
  have m := square_dimension h
  unfold primitive
  omega

lemma left_zero (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ mixed G) : onesMatrix V * Y = 0 := by
  have t := congrArg transpose (shift_centered h (X := Y) p.2)
  have s : Y.IsSymm := p.1
  rwa [transpose_mul, onesMatrix_transpose, s.eq, transpose_zero] at t

lemma defect_apply (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ mixed G) (x y : V) :
    columnDefect G x Y y = (3 * Y y x - (G.adjMatrix ℚ * Y) y x) / 7 := by
  change (projF G * Y) y x = _
  rw [projF, Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mul, left_zero h p, smul_zero, add_zero, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

lemma defect_zero (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ squareSpace G) (x : V) :
    columnDefect G x Y x = 0 := by
  have s : Opposed G Y := p.1
  rw [defect_apply h p.2, s.diag, symm_adj s.symm, _root_.SimpleGraph.mul_adjMatrix_apply,
    sum_eq_zero (fun i m => s.edge ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m))]
  ring

lemma defect_range (h : G.IsSRGWith 99 14 1 2) (c : Corners G) (x : V) :
    (primitive c).map (columnDefect G x) < eigenspaceF G := by
  rw [← range_projF_eq_eigenspaceF h]
  refine lt_of_le_not_ge ?_ ?_
  · rintro _ ⟨Y,_,rfl⟩
    exact ⟨Y.col x,rfl⟩
  intro k
  have w : (projF G).col x ∈ LinearMap.range (projF G).mulVecLin :=
    ⟨Pi.single x 1, Matrix.mulVec_single_one _ _⟩
  obtain ⟨Y,p,t⟩ := k w
  have a := defect_zero h p.1 x
  rw [t] at a
  norm_num [projF, onesMatrix, _root_.SimpleGraph.adjMatrix_apply] at a

theorem rooted_dimension (h : G.IsSRGWith 99 14 1 2) (c : Corners G) (x : V) :
    11 ≤ Module.finrank ℚ (rooted c x) := by
  have t := restrict_rank (primitive c) (columnDefect G x)
  have s := Submodule.finrank_lt_finrank_of_lt (defect_range h c x)
  rw [finrank_eigenspaceF h] at s
  have m := primitive_dimension h c
  unfold rooted
  omega

lemma rooted_column (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ rooted c x) (y : V) :
    (G.adjMatrix ℚ * Y) y x = 3 * Y y x := by
  have r : columnDefect G x Y = 0 := p.2
  have t := congrFun r y
  rw [defect_apply h p.1.1.2, Pi.zero_apply] at t
  linarith

lemma rooted_edge (h : G.IsSRGWith 99 14 1 2) (p : Y ∈ rooted c x) (e : G.Adj x y) :
    (Y * G.adjMatrix ℚ) x y = 0 := by
  have s : Opposed G Y := p.1.1.1
  rw [← symm_adj s.symm, rooted_column h p, s.edge e.symm, mul_zero]

theorem rooted_witness (h : G.IsSRGWith 99 14 1 2) (c : Corners G) (x : V) :
    ∃ Y : Matrix V V ℚ, Y ≠ 0 ∧ Opposed G Y ∧ G.adjMatrix ℚ * Y + Y * G.adjMatrix ℚ + Y = 0 ∧
      (∀ L, (Y * G.adjMatrix ℚ) (c.x L) (c.y L) + (Y * G.adjMatrix ℚ) (c.y L) (c.z L) +
        (Y * G.adjMatrix ℚ) (c.z L) (c.x L) = 0) ∧
      (∀ y, (G.adjMatrix ℚ * Y) y x = 3 * Y y x) ∧
      (∀ y, G.Adj x y → (Y * G.adjMatrix ℚ) x y = 0) := by
  have s : rooted c x ≠ ⊥ := by
    intro e
    have d := rooted_dimension h c x
    rw [e, finrank_bot] at d
    omega
  obtain ⟨Y,p,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot s
  have v : curl c Y = 0 := p.1.2
  exact ⟨Y,n,p.1.1.1,p.1.1.2.2,fun L => congrFun v L,rooted_column h p,fun _ => rooted_edge h p⟩

end Conway99.Correspondence
