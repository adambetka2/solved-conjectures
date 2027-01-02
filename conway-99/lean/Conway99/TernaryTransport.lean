module

public import Conway99.TernaryMomentBridge

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {n d : ℕ} {f : V → ZMod 3} {i j u v : V}

local notation "A" => G.adjMatrix (ZMod 3)
local notation "J" => Matrix.of (fun _ _ : V => (1 : ZMod 3))
local notation "B" => diagonal f
local notation "N" => Matrix.of (fun i j => f i + f j)
local notation "X" => ternaryDiagonal G f

theorem ternary_transport_value (h : G.IsSRGWith n d 1 2) (f : V → ZMod 3)
    (q : circuit G i u j v) :
    ternaryDiagonal G f i j = f i + f j - (f u + f v) ∧
    ternaryDiagonal G f i j = -ternaryDiagonal G f u v := by
  obtain ⟨a,b⟩ := face_square_set h q
  obtain ⟨c,e⟩ := face_square_set h q.rot
  simp only [ternaryDiagonal,of_apply,ite_eq_right (not_or.mpr ⟨q.1,a⟩),
    ite_eq_right (not_or.mpr ⟨q.2.1,c⟩),ternary_square_at,b,e,sum_pair q.2.1,
    sum_pair q.1.symm,ite_eq_right a,ite_eq_right c,add_zero]
  exact ⟨trivial,by abel⟩

lemma ternary_transport_edge (h : G.IsSRGWith n d 1 2) (p : f ∈ Ternary.labels G)
    (a : G.Adj i j) :
    f i + f j + ∑ w ∈ common G i j, f w = 0 := by
  have t : (common G i j).card = 1 := (card_common _ _).trans (h.of_adj i j a)
  obtain ⟨w,e⟩ := card_eq_one.mp t
  obtain ⟨b,c⟩ := mem_common.mp (show w ∈ common G i j by simp [e])
  rw [e,sum_singleton]
  exact Ternary.line_sum ⟨f,p⟩ a b c

lemma ternary_transport_neighbor (h : G.IsSRGWith n d 1 2) (p : f ∈ Ternary.labels G)
    (x : V) : (∑ y ∈ G.neighborFinset x, f y) = (d : ZMod 3) * f x := by
  have t : ∑ y ∈ G.neighborFinset x, (f x + f y + ∑ w ∈ common G x y, f w) = 0 :=
    sum_eq_zero fun y a => ternary_transport_edge h p (by simpa using a)
  have e (y : V) : ∑ w ∈ common G x y, f w =
      ∑ w ∈ G.neighborFinset x, if G.Adj w y then f w else 0 := by
    rw [← sum_filter]
    congr 1
    ext w
    simp [G.adj_comm w y]
  have z (w : V) (b : w ∈ G.neighborFinset x) :
      ∑ y ∈ G.neighborFinset x, (if G.Adj w y then f w else 0) = f w := by
    have a : G.Adj x w := by simpa using b
    rw [← sum_filter,show (G.neighborFinset x).filter (G.Adj w) = common G x w by
      ext; simp, sum_const,card_common,h.of_adj x w a,one_smul]
  simp_rw [e] at t
  rw [sum_add_distrib,sum_add_distrib,sum_const,_root_.SimpleGraph.card_neighborFinset_eq_degree,
    h.regular x,nsmul_eq_mul,sum_comm (f := fun y w => if G.Adj w y then f w else 0),
    sum_congr rfl z] at t
  have r : (3 : ZMod 3) = 0 := by decide
  linear_combination -t + (∑ y ∈ G.neighborFinset x, f y) * r

lemma ternary_transport_form (h : G.IsSRGWith n d 1 2) (p : f ∈ Ternary.labels G) :
    X = N - A * B * A + faceShift G f + ((d : ZMod 3) - 2) • B := by
  ext x y
  change (if x = y ∨ G.Adj x y then 0 else ternarySquare G f x y) =
    (ternarySquare G f + ((d : ZMod 3) - 2) • B) x y
  rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases a : x = y
  · subst y
    simp [ternary_square_at,common,ternary_transport_neighbor h p]
    ring
  rw [diagonal_apply_ne _ a,mul_zero,add_zero]
  by_cases b : G.Adj x y
  · rw [ite_eq_left (Or.inr b),ternary_square_at,ite_eq_left b]
    have r : (3 : ZMod 3) = 0 := by decide
    linear_combination ternary_transport_edge h p b - (f x + f y) * r
  exact ite_eq_right (not_or.mpr ⟨a,b⟩)


lemma ternary_transport_left (h : G.IsSRGWith n d 1 2) (p : f ∈ Ternary.labels G) :
    A * X = X + (1 - (d : ZMod 3)) • faceFar G f := by
  have node : A * N = (d : ZMod 3) • N := by
    ext x y
    simp only [_root_.SimpleGraph.adjMatrix_mul_apply,of_apply,sum_add_distrib,
      sum_const,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular x,
      nsmul_eq_mul,ternary_transport_neighbor h p,Matrix.smul_apply,smul_eq_mul]
    ring
  have cross : J * B * A = (d : ZMod 3) • (J * B) := by
    ext x y
    simp [Matrix.mul_diagonal,_root_.SimpleGraph.mul_adjMatrix_apply,ternary_transport_neighbor h p]
  have z : J * B + B * J = N := by ext x y; simp [add_comm]
  rw [ternary_transport_form h p,Matrix.mul_add,Matrix.mul_add,Matrix.mul_sub,node,
    faceShift,Matrix.mul_add,← Matrix.mul_assoc A (A * B) A,← Matrix.mul_assoc A A B,
    face_adj_square h,faceFar,← face_j_diag,← z]
  simp only [Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,cross]
  apply sub_eq_zero.mp
  calc
    _ = (3 : ZMod 3) • (A * B * A - A * B) := by
      rw [← Matrix.mul_assoc A B A]
      module
    _ = 0 := by rw [show (3 : ZMod 3) = 0 by decide,zero_smul]

theorem ternary_transport_entries (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ZMod 3) :
    (ternaryDiagonal G f).IsSymm ∧ (∀ i, ternaryDiagonal G f i i = 0) ∧
    (∀ ⦃i j⦄, G.Adj i j → ternaryDiagonal G f i j = 0) := by
  refine ⟨?_,fun i => ?_,fun i j a => ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply,ternaryDiagonal,of_apply,ternary_square_at,
      common_symm G j i,G.adj_comm j i,eq_comm (a := j) (b := i),add_comm (f j)]
  · simp [ternaryDiagonal]
  · simp [ternaryDiagonal,a]

theorem ternary_transport (h : G.IsSRGWith n d 1 2) (p : f ∈ Ternary.labels G) :
    A * X + X * A + X = 0 ∧ A * X - X * A = ((d : ZMod 3) - 4) • faceFar G f := by
  have l := ternary_transport_left h p
  have r := congrArg Matrix.transpose l
  have u : (faceFar G f)ᵀ = -faceFar G f := by
    ext x y
    simp only [faceFar,faceDiff,of_apply,Matrix.transpose_apply,Matrix.neg_apply,Matrix.sub_apply,
      Matrix.mul_diagonal,Matrix.diagonal_mul,_root_.SimpleGraph.adjMatrix_apply,G.adj_comm y x]
    ring
  rw [transpose_mul,transpose_add,transpose_smul,u,(ternary_transport_entries G f).1.eq,
    _root_.SimpleGraph.transpose_adjMatrix] at r
  rw [l,r]
  constructor
  · calc
      _ = (3 : ZMod 3) • X := by module
      _ = 0 := by rw [show (3 : ZMod 3) = 0 by decide,zero_smul]
  · apply sub_eq_zero.mp
    calc
      _ = (3 : ZMod 3) • ((2 - (d : ZMod 3)) • faceFar G f) := by module
      _ = 0 := by rw [show (3 : ZMod 3) = 0 by decide,zero_smul]

theorem ternary_commuting (h : G.IsSRGWith 243 22 1 2) (p : f ∈ Ternary.labels G) :
    A * X = X * A := by
  have t := (ternary_transport h p).2
  rw [show ((22 : ℕ) : ZMod 3) - 4 = 0 by decide,zero_smul] at t
  exact sub_eq_zero.mp t

theorem ternary_gradient (h : G.IsSRGWith 99 14 1 2) (p : f ∈ Ternary.labels G) :
    A * X - X * A = faceFar G f := by
  have t := (ternary_transport h p).2
  rwa [show ((14 : ℕ) : ZMod 3) - 4 = 1 by decide,one_smul] at t

end Conway99.Correspondence
