module

public import Conway99.ShiftedFields

@[expose] public section
set_option autoImplicit false

namespace Conway99.Shift

open Finset Matrix Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {P N : Finset V} {a : ℤ} {f g : V → ℤ} {x y : V}

lemma unit_sides (m : ∀ i, -1 ≤ g i ∧ g i ≤ 1) : ∃ P N : Finset V, Sides g P N := by
  refine ⟨univ.filter (fun i => g i = 1), univ.filter (fun i => g i = -1),
    disjoint_left.mpr ?_, ?_⟩
  · intro i e d
    simp at e d
    omega
  · intro i
    simp only [mark, mem_filter, mem_univ, true_and]
    have := m i
    split <;> split <;> omega

omit [Fintype V] in
lemma Sides.pos (s : Sides g P N) (e : x ∈ P) : g x = 1 := by
  simp [s.2, mark, e, disjoint_left.mp s.1 e]

omit [Fintype V] in
lemma Sides.neg (s : Sides g P N) (e : x ∈ N) : g x = -1 := by
  simp [s.2, mark, e, disjoint_right.mp s.1 e]

lemma Sides.sizes (s : Sides g P N) (p : Charged G a g) (h : G.IsSRGWith 99 14 1 2) :
    (P.card : ℤ) - N.card = 11 * a ∧ (P.card : ℤ) + N.card = ∑ i, g i ^ 2 := by
  have t := p.sum h
  simp only [s.2, sum_sub_distrib, mark_sum] at t
  refine ⟨t, ?_⟩
  rw [← mark_sum P, ← mark_sum N, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : i ∈ P
  · simp [s.pos e, mark, e, disjoint_left.mp s.1 e]
  simp only [s.2, mark, ite_eq_right e]
  split <;> norm_num

lemma mark_hit (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (P : Finset V) : ∑ i, edge G x i * mark P i = hit G P x := by
  simp [mark, hit]

lemma Sides.row (s : Sides g P N) (p : Charged G a g) (x : V) :
    hit G P x - hit G N x = 2*a - 4*g x := by
  have e := p x
  conv_lhs at e => simp only [s.2, mul_sub, sum_sub_distrib, mark_hit]
  exact e

lemma Sides.balance (s : Sides g P N) (p : Charged G a g) :
    mass G P N = mass G P P + (4 - 2*a) * P.card ∧
    mass G P N = mass G N N + (4 + 2*a) * N.card := by
  have q (x : V) (e : x ∈ P) : hit G N x = hit G P x + (4 - 2*a) := by
    linarith [s.row p x, s.pos e]
  have r (x : V) (e : x ∈ N) : hit G P x = hit G N x + (4 + 2*a) := by
    linarith [s.row p x, s.neg e]
  constructor
  · unfold mass
    rw [sum_congr rfl q, sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm (P.card : ℤ)]
  · rw [mass_symm]
    unfold mass
    rw [sum_congr rfl r, sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm (N.card : ℤ)]

omit [Fintype V] [DecidableEq V] in
lemma zero_indep (z : mass G N N = 0) : G.IsIndepSet N := by
  intro i hi j hj _
  have one : hit G N i ≤ mass G N N :=
    single_le_sum (f := hit G N) (fun k _ => hit_nonneg _ _) hi
  exact Transport.hit_zero (le_antisymm (one.trans_eq z) (hit_nonneg _ _)) hj

lemma pair_limit (h : G.IsSRGWith 99 14 1 2) (P N : Finset V) :
    ∑ i ∈ P, (hit G N i ^ 2 - hit G N i) ≤
      2 * (N.card : ℤ) * (N.card - 1) - mass G N N := by
  have b := sum_le_sum_of_subset_of_nonneg (f := fun i => hit G N i ^ 2 - hit G N i)
    (subset_univ P) (fun i _ _ => sub_nonneg.mpr (round _))
  apply b.trans
  rw [sum_sub_distrib, total h]
  simp only [sq, moment h, inter_self]
  ring_nf
  exact le_rfl

lemma Sides.wedge (s : Sides g P N) (p : Charged G a g) (h : G.IsSRGWith 99 14 1 2) :
    (4 - 2*a)*(3 - 2*a)*P.card + 2*(4 - 2*a)*mass G P P + mass G N N ≤
      2 * (N.card : ℤ) * (N.card - 1) := by
  rw [← le_sub_iff_add_le]
  apply le_trans _ (pair_limit h P N)
  unfold mass
  rw [mul_sum, ← mul_comm (P.card : ℤ), ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun i e => ?_
  have t := s.row p i
  rw [s.pos e] at t
  rw [show hit G N i = hit G P i + 4 - 2*a by linarith]
  nlinarith [round (hit G P i)]

end Conway99.Shift
