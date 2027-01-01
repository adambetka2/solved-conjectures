module

public import Conway99.SquareCurl

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {Y W : Matrix V V ℚ} {x y z : V}

def skewEdges (G : _root_.SimpleGraph V) : Submodule ℚ (Matrix V V ℚ) where
  carrier := {W | Wᵀ = -W ∧ ∀ ⦃i j⦄, ¬G.Adj i j → W i j = 0}
  add_mem' := by
    rintro X Y ⟨p,h⟩ ⟨q,k⟩
    exact ⟨by rw [transpose_add,p,q,neg_add],fun i j e => by rw [Matrix.add_apply,h e,k e,add_zero]⟩
  zero_mem' := ⟨by simp,fun _ _ _ => rfl⟩
  smul_mem' := by
    rintro c X ⟨p,h⟩
    exact ⟨by rw [transpose_smul,p,smul_neg],fun i j e => by rw [Matrix.smul_apply,h e,smul_zero]⟩

def commutator (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Module.End ℚ (Matrix V V ℚ) where
  toFun W := G.adjMatrix ℚ * W - W * G.adjMatrix ℚ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub]

omit [DecidableEq V] in
lemma commutator_apply (W : Matrix V V ℚ) :
    commutator G W = G.adjMatrix ℚ * W - W * G.adjMatrix ℚ := rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma skew_apply (p : W ∈ skewEdges G) (x y : V) : W y x = - W x y :=
  congrArg (fun M => M x y) (show Wᵀ = -W from p.1)

omit [DecidableEq V] in
lemma commutator_symm (p : W ∈ skewEdges G) : (commutator G W).IsSymm := by
  rw [Matrix.IsSymm, commutator_apply, transpose_sub, transpose_mul, transpose_mul, p.1,
    TriangleForest.adjMatrix_transpose, Matrix.neg_mul, Matrix.mul_neg]
  abel

omit [DecidableEq V] in
lemma skew_row (p : W ∈ skewEdges G) (x : V) :
    (W * G.adjMatrix ℚ) x x = (W * onesMatrix V) x x := by
  rw [_root_.SimpleGraph.mul_adjMatrix_apply, Matrix.mul_apply]
  simp only [onesMatrix, Matrix.of_apply, mul_one]
  exact sum_subset (subset_univ _) fun u _ m => p.2 (by simpa using m)

omit [DecidableEq V] in
lemma commutator_diag (p : W ∈ skewEdges G) (x : V) :
    commutator G W x x = -2 * (W * onesMatrix V) x x := by
  have t := congrArg (fun M => M x x)
    (show (G.adjMatrix ℚ * W)ᵀ = -(W * G.adjMatrix ℚ) by
      rw [transpose_mul, p.1, TriangleForest.adjMatrix_transpose, Matrix.neg_mul])
  rw [Matrix.transpose_apply, Matrix.neg_apply] at t
  rw [commutator_apply, Matrix.sub_apply, t, skew_row p]
  ring

lemma commutator_adj_diag (h : G.IsSRGWith 99 14 1 2) (p : W ∈ skewEdges G) (x : V) :
    (commutator G W * G.adjMatrix ℚ) x x = -(W * onesMatrix V) x x := by
  let A := G.adjMatrix ℚ
  have r : (A * W * A)ᵀ = -(A * W * A) := by
    rw [transpose_mul, transpose_mul, p.1, show Aᵀ = A from TriangleForest.adjMatrix_transpose,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have z : (G.adjMatrix ℚ * W * G.adjMatrix ℚ) x x = 0 := by
    have e := congrArg (fun M => M x x) r
    rw [Matrix.transpose_apply, Matrix.neg_apply] at e
    change (A * W * A) x x = 0
    linarith
  rw [commutator_apply, Matrix.sub_mul, Matrix.sub_apply, z, Matrix.mul_assoc,
    adjMatrix_sq_rat h, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    p.2 (by simp : ¬G.Adj x x), skew_row p, smul_eq_mul, smul_eq_mul]
  ring

def rowInverse (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  (1/3 : ℚ) • projOne V - (1/8 : ℚ) • projE G - (1/15 : ℚ) • projF G

lemma row_inverse (h : G.IsSRGWith 99 14 1 2) :
    rowInverse G * G.adjMatrix ℚ - (11 : ℚ) • rowInverse G = 1 := by
  unfold rowInverse
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    projOne_mul_adjMatrix h, projE_mul_adjMatrix h, projF_mul_adjMatrix h,
    ← projOne_add_projE_add_projF (G := G)]
  module

lemma lift_difference (h : G.IsSRGWith 99 14 1 2) (p : W ∈ skewEdges G) (s : Opposed G Y)
    (r : commutator G W - Y ∈ closeSpace G) :
    rowInverse G * (Y * onesMatrix V) = W * onesMatrix V := by
  have t : Y * onesMatrix V = G.adjMatrix ℚ * (W * onesMatrix V) - (11 : ℚ) • (W * onesMatrix V) := by
    ext i j
    have f := close_row r i
    have a : (Y * G.adjMatrix ℚ) i i = 0 := by
      rw [_root_.SimpleGraph.mul_adjMatrix_apply]
      exact sum_eq_zero fun _ m => s.edge ((_root_.SimpleGraph.mem_neighborFinset _ _ _).mp m)
    rw [Matrix.sub_mul, Matrix.sub_mul,
      Matrix.sub_apply, Matrix.sub_apply, commutator_adj_diag h p, a, Matrix.sub_apply, commutator_diag p, s.diag,
      commutator_apply, Matrix.sub_mul, Matrix.mul_assoc W, adjMatrix_mul_ones h,
      Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at f
    have k (M : Matrix V V ℚ) : (M * onesMatrix V) i j = (M * onesMatrix V) i i := rfl
    rw [Matrix.sub_apply, ← Matrix.mul_assoc, k, k, Matrix.smul_apply, smul_eq_mul, k]
    linarith
  rw [t, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.sub_mul,
    row_inverse h, Matrix.one_mul]

lemma lift_rows (h : G.IsSRGWith 99 14 1 2) (p : W ∈ skewEdges G) (s : Opposed G Y)
    (u : Y * onesMatrix V = 0) (r : commutator G W - Y ∈ closeSpace G) : W * onesMatrix V = 0 := by
  rw [← lift_difference h p s r,u, Matrix.mul_zero]

lemma centered_lift (h : G.IsSRGWith 99 14 1 2) (p : W ∈ skewEdges G) (q : Y ∈ squareSpace G)
    (r : commutator G W - Y ∈ closeSpace G) : W * onesMatrix V = 0 :=
  lift_rows h p q.1 (shift_centered h q.2.2) r

lemma commutator_difference (h : G.IsSRGWith 99 14 1 2) (W : Matrix V V ℚ) :
    shift G (commutator G W) = (2 : ℚ) • (onesMatrix V * W - W * onesMatrix V) := by
  rw [shift_apply, commutator_apply, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.mul_assoc W, adjMatrix_sq_rat h, Matrix.add_mul, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
  module

lemma commutator_shift (h : G.IsSRGWith 99 14 1 2) (p : W ∈ skewEdges G)
    (e : W * onesMatrix V = 0) : shift G (commutator G W) = 0 := by
  have t := congrArg transpose e
  rw [transpose_mul, onesMatrix_transpose, p.1, Matrix.mul_neg, transpose_zero, neg_eq_zero] at t
  rw [commutator_difference h, e, t, sub_zero, smul_zero]

lemma lift_remainder (h : G.IsSRGWith 99 14 1 2) (p : W ∈ skewEdges G) (q : Y ∈ squareSpace G)
    (r : commutator G W - Y ∈ closeSpace G) : commutator G W - Y ∈ edgeKernel G := by
  refine ⟨r, LinearMap.mem_ker.mpr ?_⟩
  rw [map_sub, commutator_shift h p (centered_lift h p q r),
    show shift G Y = 0 from q.2.2, sub_zero]

end Conway99.Correspondence
