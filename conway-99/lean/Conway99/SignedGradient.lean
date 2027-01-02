module

public import Conway99.FaceComplex

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {n d : ℕ} {R : Type*} [CommRing R] {X : Matrix V V R} {z : V → R}

local notation "A" => G.adjMatrix R
local notation "J" => Matrix.of (fun _ _ : V => (1 : R))

theorem signed_gradient_closed (h : G.IsSRGWith n d 1 2)
    (k : A * X + X * A + X = 0) (e : A * X - X * A = faceFar G z) :
    A * faceFar G z + faceFar G z * A + faceFar G z = 0 := by
  rw [← e,face_two_law h,← face_sum_law h,k,Matrix.mul_zero,Matrix.zero_mul,sub_zero]

theorem signed_gradient_constant (h : G.IsSRGWith n d 1 2)
    (k : A * X + X * A + X = 0) (e : A * X - X * A = faceFar G z) (i j : V) :
    ((d : R) - 1) * z i + (A *ᵥ z) i = ((d : R) - 1) * z j + (A *ᵥ z) j := by
  have t := signed_gradient_closed h k e
  rw [faceFar, Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_comm, sub_add_sub_comm,
    face_diff_adj h, face_two_law h, face_j_diag] at t
  have q := congrArg (fun M : Matrix V V R => M i j) t
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
    faceDiff, faceOperator, of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at q
  linear_combination -q

private lemma gradient_vanish (z : V → R) {i j : V} (a : G.Adj i j) :
    faceFar G z i j = 0 := by
  simp only [faceFar, faceDiff, Matrix.sub_apply, of_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, _root_.SimpleGraph.adjMatrix_apply, ite_eq_left a, one_mul, mul_one, sub_self]

theorem signed_gradient_square (h : G.IsSRGWith n d 1 2)
    (k : A * X + X * A + X = 0) (e : A * X - X * A = faceFar G z)
    (a : ∀ i, X i i = 0) :
    A * faceFar G z - faceFar G z * A = (4 * (d : R) - 7) • X := by
  have s := signed_gradient_closed h k e
  have u : faceFar G z = (2 : R) • (A * X) + X := by
    linear_combination (norm := module) -e - k
  have t : A * faceFar G z - faceFar G z * A =
      (4 * (d : R) - 7) • X + (8 : R) • (J * X) := by
    calc
      _ = (2 : R) • (A * faceFar G z) + faceFar G z := by
        linear_combination (norm := module) -s
      _ = _ := by
        rw [u, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, face_adj_square h]
        simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
        module
  have v (j : V) : (A * faceFar G z - faceFar G z * A) j j = 0 := by
    rw [Matrix.sub_apply, _root_.SimpleGraph.adjMatrix_mul_apply,
      _root_.SimpleGraph.mul_adjMatrix_apply, ← sum_sub_distrib]
    refine sum_eq_zero fun i m => ?_
    have b : G.Adj j i := by simpa using m
    rw [gradient_vanish z b.symm, gradient_vanish z b, sub_zero]
  ext i j
  have q := v j
  rw [t] at q ⊢
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, of_apply, one_mul, a,
    smul_zero, zero_add] at q ⊢
  rw [q, add_zero]

theorem signed_gradient_difference (h : G.IsSRGWith n d 1 2) (z : V → R) :
    A * faceFar G z - faceFar G z * A =
    ((d : R) - 2) • Matrix.of (fun i j => z i + z j) -
    Matrix.of (fun i j => (A *ᵥ z) i + (A *ᵥ z) j) - (2 * ((d : R) - 2)) • diagonal z +
    faceShift G z + (2 : R) • (A * diagonal z * A) := by
  let N := Matrix.of (fun i j => z i + z j)
  let B := Matrix.of (fun i j => (A *ᵥ z) i + (A *ᵥ z) j)
  have f : J * diagonal z + diagonal z * J = N := by
    ext x y
    simp [N,add_comm]
  have t : A * faceDiff z - faceDiff z * A = (d : R) • N - B := by
    ext i j
    simp only [N, B, faceDiff, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      _root_.SimpleGraph.adjMatrix_mul_apply, _root_.SimpleGraph.mul_adjMatrix_apply, of_apply,
      _root_.SimpleGraph.adjMatrix_mulVec_apply, sum_sub_distrib, sum_const,
      _root_.SimpleGraph.card_neighborFinset_eq_degree, h.regular i, h.regular j, nsmul_eq_mul]
    ring
  rw [faceFar, Matrix.mul_sub,Matrix.sub_mul,sub_sub_sub_comm,t,Matrix.mul_sub,Matrix.sub_mul,
    ← Matrix.mul_assoc A A, ← Matrix.mul_assoc A (diagonal z) A, Matrix.mul_assoc (diagonal z) A A,
    face_adj_square h,faceShift]
  change _ = ((d : R) - 2) • N - B - _ + _ + _
  simp only [← f, Matrix.sub_mul,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  module

private lemma gradient_edge (h : G.IsSRGWith n d 1 2)
    (k : A * X + X * A + X = 0) (e : A * X - X * A = faceFar G z)
    (a : ∀ i, X i i = 0) (b : ∀ ⦃i j⦄, G.Adj i j → X i j = 0)
    {i j u : V} (ij : G.Adj i j) (iu : G.Adj i u) (ju : G.Adj j u) :
    ((d : R) - 1) * (z i + z j) - ((A *ᵥ z) i + (A *ᵥ z) j) + 2 * z u = 0 := by
  have t := signed_gradient_square h k e a
  rw [signed_gradient_difference h] at t
  have v := congrArg (fun M : Matrix V V R => M i j) t
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, of_apply,
    Matrix.diagonal_apply_ne _ ij.ne, b ij, faceShift, Matrix.mul_diagonal, Matrix.diagonal_mul,
    _root_.SimpleGraph.adjMatrix_apply, ite_eq_left ij, one_mul, mul_one, mul_zero,
    face_lift_value, face_triangle_set h ij ju iu.symm, sum_singleton] at v
  linear_combination v

theorem signed_gradient_potential (h : G.IsSRGWith n d 1 2)
    (k : A * X + X * A + X = 0) (e : A * X - X * A = faceFar G z)
    (a : ∀ i, X i i = 0) (b : ∀ ⦃i j⦄, G.Adj i j → X i j = 0) (i j : V) :
    2 * ((d : R) - 2) * z i = 2 * ((d : R) - 2) * z j := by
  have t {x y : V} (xy : G.Adj x y) :
      2 * ((d : R) - 2) * z x = 2 * ((d : R) - 2) * z y := by
    have p : 0 < (common G x y).card := by rw [card_common,h.of_adj x y xy]; decide
    obtain ⟨u,m⟩ := card_pos.mp p
    obtain ⟨xu,yu⟩ := mem_common.mp m
    linear_combination gradient_edge h k e a b xu xy yu.symm -
      gradient_edge h k e a b yu xy.symm xu.symm + signed_gradient_constant h k e x y
  by_cases q : i = j
  · rw [q]
  by_cases r : G.Adj i j
  · exact t r
  have s : 0 < (common G i j).card := by rw [card_common,h.of_not_adj q r]; decide
  obtain ⟨u,m⟩ := card_pos.mp s
  exact (t (mem_common.mp m).1).trans (t (mem_common.mp m).2).symm

theorem signed_gradient_annihilator (h : G.IsSRGWith n d 1 2)
    (k : A * X + X * A + X = 0) (e : A * X - X * A = faceFar G z)
    (a : ∀ i, X i i = 0) (b : ∀ ⦃i j⦄, G.Adj i j → X i j = 0) :
    (2 * ((d : R) - 2) * (4 * (d : R) - 7)) • X = 0 := by
  have v : (2 * ((d : R) - 2)) • faceFar G z = 0 := by
    ext i j
    by_cases q : G.Adj i j
    · rw [Matrix.smul_apply, gradient_vanish z q, smul_zero, Matrix.zero_apply]
    simp only [faceFar,faceDiff,Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.of_apply, _root_.SimpleGraph.adjMatrix_apply, ite_eq_right q,
      mul_zero, zero_mul, sub_zero, smul_eq_mul, Matrix.zero_apply]
    rw [mul_sub,signed_gradient_potential h k e a b i j,sub_self]
  rw [← smul_smul, ← signed_gradient_square h k e a, smul_sub, ← Matrix.mul_smul, ← Matrix.smul_mul,
    v, Matrix.mul_zero, Matrix.zero_mul, sub_zero]

end Conway99.Correspondence
