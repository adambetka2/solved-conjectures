module

public import Conway99.SquareMatches

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v i j a b : V} {X Y W : Matrix V V ℚ} {c : Corners G}

open Diagonal
local notation "A" => G.adjMatrix ℚ
local notation "P" => signProjection G
local notation "N" => G.neighborFinset
local notation "d" => impulse x y u v

lemma adjacent_mass (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    (∑ a ∈ N x, ∑ b ∈ N y, A a b) = 26 := by
  have t : A * (A * A) = (13 : ℚ) • A - (12 : ℚ) • (1 : Matrix V V ℚ) +
      (26 : ℚ) • onesMatrix V := by
    rw [adjMatrix_sq_rat h,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.mul_one,adjMatrix_sq_rat h,adjMatrix_mul_ones h]
    module
  have z := congrArg (fun M : Matrix V V ℚ => M x y) t
  obtain ⟨i,j⟩ := mem_across.mp m
  have f (a : V) : (A * A) a y = ∑ b ∈ N y, A a b := by
    rw [Matrix.mul_apply]
    simp only [show ∀ b, A b y = A y b from fun b => (G.isSymm_adjMatrix (α := ℚ)).apply y b,
      _root_.SimpleGraph.adjMatrix_apply,mul_ite,mul_one,mul_zero,← sum_filter,
      _root_.SimpleGraph.neighborFinset_eq_filter]
  change (A * (A * A)) x y = _ at z
  rw [_root_.SimpleGraph.adjMatrix_mul_apply] at z
  simp only [f,Matrix.add_apply, Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,
    ite_eq_right i,show A x y = 0 by simp [j],smul_eq_mul,mul_zero,onesMatrix,Matrix.of_apply,
    mul_one,sub_zero,zero_add] at z
  exact z

lemma across_mass (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    (∑ a ∈ N x, ∑ b ∈ N y, if b ∈ across G a then (1 : ℚ) else 0) = 168 := by
  have t (a b : V) : (if b ∈ across G a then (1 : ℚ) else 0) =
      1 - A a b - if a = b then 1 else 0 := by
    by_cases q : a = b
    · subst b; simp
    simp only [mem_across,_root_.SimpleGraph.adjMatrix_apply]
    by_cases v : G.Adj a b <;> simp [q,v]
  have z : (∑ a ∈ N x, ∑ b ∈ N y, if a = b then (1 : ℚ) else 0) = 2 := by
    simp only [sum_ite_eq,sum_boole,filter_mem_eq_inter]
    change (#(common G x y) : ℚ) = _
    rw [two h m,Nat.cast_ofNat]
  simp only [t,sum_sub_distrib,z,adjacent_mass h m,sum_const,
    _root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular x,h.regular y]
  norm_num

lemma pair_match_mass (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    (∑ a ∈ N x, ∑ b ∈ N y, A y a * A x b) = 4 := by
  have t {x y : V} (s : y ∈ across G x) : (∑ i ∈ N x, A y i) = 2 := by
    simp only [_root_.SimpleGraph.adjMatrix_apply,sum_boole]
    have w : (N x).filter (G.Adj y) = common G x y := by ext; simp
    rw [w,two h s,Nat.cast_ofNat]
  rw [← sum_mul_sum,t m,t (mem_across.mpr ⟨(mem_across.mp m).1.symm,
    fun e => (mem_across.mp m).2 e.symm⟩)]
  norm_num

lemma pair_match_far (h : G.IsSRGWith 99 14 1 2) (m : y ∈ across G x) :
    (∑ a ∈ N x, ∑ b ∈ N y, if a ≠ b then A y a * A x b else 0) = 2 := by
  have t (a b : V) (w : G.Adj x a) (z : G.Adj y b) :
      (if a ≠ b then A y a * A x b else 0) =
      A y a * A x b - if a = b then 1 else 0 := by
    by_cases k : a = b
    · subst b; simp [w,z]
    simp [k]
  have z : (∑ a ∈ N x, ∑ b ∈ N y, if a = b then (1 : ℚ) else 0) = 2 := by
    simp only [sum_ite_eq,sum_boole,filter_mem_eq_inter]
    change (#(common G x y) : ℚ) = _
    rw [two h m,Nat.cast_ofNat]
  calc
    _ = ∑ a ∈ N x, ∑ b ∈ N y, (A y a * A x b - if a = b then 1 else 0) :=
      sum_congr rfl fun a p => sum_congr rfl fun b q => t a b (by simpa using p) (by simpa using q)
    _ = 2 := by simp only [sum_sub_distrib,pair_match_mass h m,z]; norm_num

omit [Fintype V] [DecidableEq V] in
lemma adj_nonneg_rat (x y : V) : 0 ≤ A x y := by
  rw [_root_.SimpleGraph.adjMatrix_apply]
  split <;> norm_num

lemma matched_entry (h : G.IsSRGWith 99 14 1 2)
    (l : G.Adj x a) (r : G.Adj y b) :
    2 * P (A * d * A) a b ≤ (if b ∈ across G a then 1 else 0) +
      (if a ≠ b then A y a * A x b else 0) + squareMatches G u v a b := by
  by_cases m : b ∈ across G a
  · obtain ⟨i,j,q⟩ := circuit_of_across h m
    have s : (A * d * A).IsSymm := by
      rw [Matrix.IsSymm,transpose_mul,transpose_mul,adjMatrix_transpose,(impulse_symm _ _ _ _).eq,
        Matrix.mul_assoc]
    rw [sign_circuit h _ q,s.apply a b,s.apply i j,matches_pair h q,sandwich_impulse,
      sandwich_impulse,ite_eq_left m,ite_eq_left q.1,
      (G.isSymm_adjMatrix (α := ℚ)).apply x a,(G.isSymm_adjMatrix (α := ℚ)).apply y a,
      (G.isSymm_adjMatrix (α := ℚ)).apply u i,(G.isSymm_adjMatrix (α := ℚ)).apply v i,
      show A x a = 1 by simp [l],show A y b = 1 by simp [r]]
    linarith only [mul_nonneg (adj_nonneg_rat (G := G) a u) (adj_nonneg_rat (G := G) v b),
      mul_nonneg (adj_nonneg_rat (G := G) a v) (adj_nonneg_rat (G := G) u b),
      mul_nonneg (adj_nonneg_rat (G := G) i x) (adj_nonneg_rat (G := G) y j),
      mul_nonneg (adj_nonneg_rat (G := G) i y) (adj_nonneg_rat (G := G) x j)]
  rw [sign_apply,ite_eq_right m,ite_eq_right m,mul_zero,zero_add]
  exact add_nonneg (by split; exact mul_nonneg (adj_nonneg_rat _ _) (adj_nonneg_rat _ _); exact le_rfl)
    (matches_nonneg _ _ _ _)

omit [DecidableEq V] in
lemma neighbor_sandwich (X : Matrix V V ℚ) (x y : V) :
    (A * X * A) x y = ∑ a ∈ N x, ∑ b ∈ N y, X a b := by
  rw [Matrix.mul_assoc,_root_.SimpleGraph.adjMatrix_mul_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_apply]
  simp only [show ∀ b, A b y = A y b from fun b => (G.isSymm_adjMatrix (α := ℚ)).apply y b,
    _root_.SimpleGraph.adjMatrix_apply,mul_ite,mul_one,mul_zero,← sum_filter,
    _root_.SimpleGraph.neighborFinset_eq_filter]

lemma matched_sum (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    (A * (P (A * d * A)) * A) x y ≤ 114 := by
  have m := mem_across.mpr ⟨q.1,q.missing h⟩
  have t := sum_le_sum (s := N x) fun a l => sum_le_sum (s := N y) fun b r =>
    matched_entry (u := u) (v := v) (a := a) (b := b) (x := x) (y := y) h
      (by simpa using l) (by simpa using r)
  simp only [sum_add_distrib,← mul_sum,across_mass h m,pair_match_far h m] at t
  rw [neighbor_sandwich]
  linarith only [t,square_matches h q]

lemma matched_return (h : G.IsSRGWith 99 14 1 2) (q : circuit G x u y v) :
    P (A * (P (A * d * A)) * A) x y ≤ 114 := by
  have t := matched_sum h q.rot
  rw [impulse_turn,Matrix.mul_neg,Matrix.neg_mul,map_neg,Matrix.mul_neg,Matrix.neg_mul,
    Matrix.neg_apply] at t
  have p : Opposed G (P (A * d * A)) := (sign_proj h).map_mem _
  have s : (A * P (A * d * A) * A).IsSymm := by
    rw [Matrix.IsSymm,transpose_mul,transpose_mul,adjMatrix_transpose,p.symm.eq,← Matrix.mul_assoc]
  rw [sign_circuit h _ q,s.apply x y,s.apply u v]
  linarith only [t,matched_sum h q]

end Conway99.Correspondence
