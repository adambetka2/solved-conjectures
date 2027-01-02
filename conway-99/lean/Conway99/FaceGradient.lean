module

public import Conway99.SquareWeights
public import Mathlib.Tactic.Module

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {n d : ℕ} {R : Type*} [CommRing R] {X Y W : Matrix V V R} {i j u v : V}

local notation "A" => G.adjMatrix R
local notation "J" => Matrix.of (fun _ _ : V => (1 : R))

def faceDiff (f : V → R) : Matrix V V R := Matrix.of fun i j => f j - f i

def faceRows (Y : Matrix V V R) : V → R := fun i => ∑ j, Y i j

def faceFar (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → R) : Matrix V V R :=
  faceDiff f - (G.adjMatrix R * diagonal f - diagonal f * G.adjMatrix R)

def faceShift (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → R) : Matrix V V R :=
  G.adjMatrix R * diagonal f + diagonal f * G.adjMatrix R

def faceOperator (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (f : V → R) : V → R :=
  (d : R) • f + G.adjMatrix R *ᵥ f

def faceLift (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : V → R) : Matrix V V R :=
  Matrix.of (fun i j => f i + f j) + G.adjMatrix R * diagonal f * G.adjMatrix R -
    diagonal ((2 : R) • f + G.adjMatrix R *ᵥ f)

def facePerimeter (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (W : Matrix V V R) :
    Matrix V V R :=
  G.adjMatrix R * W + W * G.adjMatrix R + W - diagonal ((2 : R) • faceRows W)

structure PairedEntries (G : _root_.SimpleGraph V) (Y : Matrix V V R) : Prop where
  symm : Y.IsSymm
  diag : ∀ i, Y i i = 0
  paired : ∀ ⦃i u j v⦄, circuit G i u j v → Y i j = Y u v

structure FaceEntries (G : _root_.SimpleGraph V) (Y : Matrix V V R) : Prop
    extends PairedEntries G Y where
  triangle : ∀ ⦃i j u⦄, G.Adj i j → G.Adj j u → G.Adj u i → Y i j = Y j u

lemma face_adj_square (h : G.IsSRGWith n d 1 2) :
    A * A = ((d : R) - 2) • (1 : Matrix V V R) + (2 : R) • J - A := by
  rw [← sq, h.matrix_eq]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply]
  simp only [smul_eq_mul, nsmul_eq_mul, Matrix.one_apply, _root_.SimpleGraph.adjMatrix_apply, _root_.SimpleGraph.compl_adj]
  by_cases a : i = j
  · subst j
    simp
  · by_cases e : G.Adj i j <;> simp [a,e]
    ring

omit [DecidableEq V] in
lemma face_j_rows (s : Y.IsSymm) : J * Y - Y * J = faceDiff (faceRows Y) := by
  ext i j
  simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.of_apply,one_mul,mul_one,faceDiff,faceRows]
  exact congrArg (fun z => z - ∑ k, Y i k) (sum_congr rfl fun k _ => s.apply _ _)

lemma face_j_diag (f : V → R) : J * diagonal f - diagonal f * J = faceDiff f := by
  ext i j
  simp [faceDiff]

lemma face_two_law (h : G.IsSRGWith n d 1 2) (X : Matrix V V R) :
    A * (A * X - X * A) + (A * X - X * A) * A + (A * X - X * A) =
      (2 : R) • (J * X - X * J) := by
  rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc X,
    face_adj_square h,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul]
  module

lemma face_sum_law (h : G.IsSRGWith n d 1 2) (X : Matrix V V R) :
    A * (A * X + X * A + X) - (A * X + X * A + X) * A =
      (2 : R) • (J * X - X * J) := by
  rw [← face_two_law h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc A X A]
  abel


theorem face_shift_iff (h : G.IsSRGWith n d 1 2) (f : V → R) :
    A * Y - Y * A = faceDiff f ↔
      A * (Y - faceShift G f) - (Y - faceShift G f) * A = -faceFar G f := by
  have t := face_sum_law h (diagonal f)
  rw [face_j_diag,Matrix.mul_add,Matrix.add_mul,add_sub_add_comm,two_smul] at t
  change A * faceShift G f - faceShift G f * A + _ = _ at t
  rw [Matrix.mul_sub,Matrix.sub_mul,sub_sub_sub_comm,eq_sub_of_add_eq t,faceFar]
  constructor
  · intro e
    rw [e]
    abel
  · intro e
    rw [eq_add_of_sub_eq e]
    abel

theorem face_perimeter_closed (h : G.IsSRGWith n d 1 2) (s : W.IsSymm) :
    A * facePerimeter G W - facePerimeter G W * A = faceFar G ((2 : R) • faceRows W) := by
  have z : faceDiff ((2 : R) • faceRows W) = (2 : R) • faceDiff (faceRows W) := by
    ext i j
    simp [faceDiff,mul_sub]
  unfold facePerimeter faceFar
  rw [Matrix.mul_sub,Matrix.sub_mul,sub_sub_sub_comm,face_sum_law h,face_j_rows s,z]


omit [DecidableEq V] in
lemma face_diff_adj (h : G.IsSRGWith n d 1 2) (f : V → R) :
    A * faceDiff f + faceDiff f * A = faceDiff (faceOperator G d f) := by
  ext i j
  simp only [faceDiff,faceOperator,Matrix.add_apply,_root_.SimpleGraph.adjMatrix_mul_apply,
    _root_.SimpleGraph.mul_adjMatrix_apply,Matrix.of_apply,sum_sub_distrib,sum_const,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular i,h.regular j,nsmul_eq_mul,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,_root_.SimpleGraph.adjMatrix_mulVec_apply]
  abel

theorem face_obstruction (h : G.IsSRGWith n d 1 2) (s : Y.IsSymm) (g : V → R)
    (c : A * Y - Y * A = faceFar G g) :
    faceDiff (faceOperator G d g) - faceDiff g = (2 : R) • faceDiff (faceRows Y) := by
  have a := face_two_law h Y
  rw [c,face_j_rows s,faceFar,Matrix.mul_sub,Matrix.sub_mul,sub_add_sub_comm,sub_add_sub_comm,
    face_diff_adj h,face_two_law h,face_j_diag,two_smul] at a
  rw [← a]
  abel


omit [DecidableEq V] in
lemma face_node_adj (h : G.IsSRGWith n d 1 2) (f : V → R) :
    A * Matrix.of (fun i j => f i + f j) - Matrix.of (fun i j => f i + f j) * A =
      faceDiff (faceOperator G d f) - (2 : R) • faceDiff (A *ᵥ f) := by
  ext i j
  simp only [faceDiff,faceOperator,Matrix.sub_apply,_root_.SimpleGraph.adjMatrix_mul_apply,
    _root_.SimpleGraph.mul_adjMatrix_apply,Matrix.of_apply,sum_add_distrib,sum_const,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular i,h.regular j,nsmul_eq_mul,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,_root_.SimpleGraph.adjMatrix_mulVec_apply, Matrix.smul_apply]
  ring

lemma face_cross_adj (f : V → R) :
    J * diagonal f * A - A * (diagonal f * J) = faceDiff (A *ᵥ f) := by
  ext i j
  simp [faceDiff,_root_.SimpleGraph.mul_adjMatrix_apply,_root_.SimpleGraph.adjMatrix_mul_apply,
    _root_.SimpleGraph.adjMatrix_mulVec_apply]


lemma face_sandwich_adj (h : G.IsSRGWith n d 1 2) (f : V → R) :
    A * (A * diagonal f * A) - A * diagonal f * A * A =
      (2 : R) • faceDiff (A *ᵥ f) - ((d : R) - 2) • (A * diagonal f - diagonal f * A) := by
  rw [← face_cross_adj, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc (A * diagonal f) A A, face_adj_square h]
  simp only [Matrix.sub_mul,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
  module

theorem face_lift_commute (h : G.IsSRGWith n d 1 2) (f : V → R) :
    A * faceLift G f - faceLift G f * A = faceFar G (faceOperator G d f) := by
  unfold faceLift faceFar
  rw [Matrix.mul_sub,Matrix.sub_mul,sub_sub_sub_comm,Matrix.mul_add,Matrix.add_mul,
    add_sub_add_comm,face_node_adj h,face_sandwich_adj h]
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_diagonal,
    Matrix.diagonal_mul,faceOperator,Pi.add_apply,Pi.smul_apply]
  ring


lemma face_far_congr {f g : V → R} (e : faceDiff f = faceDiff g) :
    faceFar G f = faceFar G g := by
  ext i j
  have t := congrArg (fun M : Matrix V V R => M i j) e
  change f j - f i = g j - g i at t
  simp only [faceFar,e,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  rw [mul_comm (f i),mul_comm (g i),← mul_sub,← mul_sub,t]

lemma face_operator_twice (h : G.IsSRGWith n d 1 2)
    (b : R) (unit : b * (((d : R) - 1)^2 + 1) = (2 : R))
    (g s : V → R) :
    faceDiff (faceOperator G d (g + b • (A *ᵥ s - ((d : R) - 1) • s))) =
      faceDiff (faceOperator G d g) - (2 : R) • faceDiff s := by
  have a : ∀ i : V, (J *ᵥ s) i = ∑ j, s j := by
    intro i
    simp [Matrix.mulVec,dotProduct]
  simp only [faceOperator,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_sub,
    Matrix.mulVec_mulVec,face_adj_square h,Matrix.sub_mulVec,Matrix.add_mulVec,
    Matrix.smul_mulVec,Matrix.one_mulVec]
  ext i j
  simp only [faceDiff,Matrix.of_apply,Matrix.sub_apply,Matrix.smul_apply,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,a]
  linear_combination (s i - s j) * unit

end Conway99.Correspondence
