module

public import Conway99.BalancedRows
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section
set_option autoImplicit false

namespace Conway99.Shift

open Finset Matrix Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {P N : Finset V} {a : ℤ} {f g : V → ℤ} {x y : V}

def Charged (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (a : ℤ) (g : V → ℤ) : Prop :=
  ∀ x, ∑ y, edge G x y * g y = 2 * a - 4 * g x

def Sides (g : V → ℤ) (P N : Finset V) : Prop :=
  Disjoint P N ∧ ∀ x, g x = mark P x - mark N x

def column (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℤ :=
  edge G x y - 3 * (if x = y then 1 else 0)

def pattern (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (a : ℤ) (P N : Finset V) : Prop :=
  (a = 1 ∧ P.card = 16 ∧ N.card = 5 ∧ G.IsIndepSet P ∧ mass G N N = 2) ∨
  (a = 2 ∧ ((P.card = 22 ∧ N = ∅ ∧ G.IsIndepSet P) ∨
    (P.card = 24 ∧ N.card = 2 ∧ G.IsIndepSet N)))

omit [DecidableEq V] in
lemma Charged.sum (p : Charged G a g) (h : G.IsSRGWith 99 14 1 2) :
    ∑ i, g i = 11 * a := by
  have e := sum_congr (s₁ := univ) rfl (fun x _ => p x)
  rw [sum_comm, sum_sub_distrib, ← mul_sum, sum_const, card_univ, h.card, nsmul_eq_mul] at e
  have hd (i : V) : ∑ x, edge G x i = 14 :=
    (sum_congr rfl fun x _ => Rigidity.symm x i).trans (Rigidity.degree h i)
  simp_rw [← sum_mul, hd, ← mul_sum] at e
  norm_num at e
  linarith

omit [DecidableEq V] in
lemma Charged.neg (p : Charged G a g) : Charged G (-a) (-g) := by
  intro i
  simp only [Pi.neg_apply, mul_neg, sum_neg_distrib, p i]
  ring

omit [DecidableEq V] in
lemma Charged.sub {b : ℤ} (p : Charged G a g) (q : Charged G b f) :
    Charged G (a - b) (g - f) := by
  intro i
  simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, p i, q i]
  ring

lemma column_charge (h : G.IsSRGWith 99 14 1 2) (x : V) : Charged G 1 (column G x) := by
  intro i
  have pair' : ∑ y, edge G i y * edge G x y =
      (if x = i then 12 else 0) + 2 - edge G x i := by
    refine (sum_congr rfl fun y _ => ?_).trans (Rigidity.pair h x i)
    rw [Rigidity.symm (G := G) i y, Rigidity.symm (G := G) x y, mul_comm]
  unfold column
  simp only [mul_sub, sum_sub_distrib, pair', mul_ite, mul_zero, mul_one, sum_ite_eq, mem_univ,
    ite_true]
  rw [Rigidity.symm (G := G) i x]
  split <;> ring

lemma round (t : ℤ) : t ≤ t ^ 2 := by
  rcases le_or_gt t 0 with b|b <;> nlinarith [sq_nonneg t]

omit [DecidableEq V] in
lemma Charged.rounding (p : Charged G a g) (h : G.IsSRGWith 99 14 1 2) :
    11 * a ≤ ∑ i, g i ^ 2 := by
  rw [← p.sum h]
  exact sum_le_sum fun i _ => round _

omit [DecidableEq V] in
lemma Charged.entry (p : Charged G a g) (h : G.IsSRGWith 99 14 1 2) (x : V) :
    7*a + 8*g x + (g x ^ 2 - g x) ≤ ∑ i, g i ^ 2 := by
  let d := fun y => g y ^ 2 - g y + 2 * (edge G x y * g y)
  have dn (y : V) (hy : y ∈ univ) : 0 ≤ d y := by
    unfold d edge
    split <;> nlinarith [round (g y), round (-g y)]
  have e := single_le_sum dn (mem_univ x)
  simp only [d, sum_add_distrib, sum_sub_distrib, ← mul_sum, p x, p.sum h] at e
  rw [show edge G x x = 0 by simp [edge]] at e
  linarith

omit [DecidableEq V] in
lemma Charged.upper (p : Charged G a g) (h : G.IsSRGWith 99 14 1 2)
    (m : ∑ i, g i ^ 2 < 7*a + 18) (x : V) : g x ≤ 1 := by
  by_contra! e
  nlinarith [p.entry h x]

lemma column_energy (h : G.IsSRGWith 99 14 1 2) (x : V) :
    ∑ i, column G x i ^ 2 = 23 := by
  have e (i : V) : column G x i ^ 2 = edge G x i + if x = i then 9 else 0 := by
    by_cases q : x = i
    · subst i
      simp [column, edge]
    simp only [column, edge, ite_eq_right q]
    split <;> norm_num
  simp only [e, sum_add_distrib, Rigidity.degree h, sum_ite_eq, mem_univ, ite_true]
  norm_num

lemma Charged.dot_column (p : Charged G a g) (x : V) :
    ∑ i, column G x i * g i = 2*a - 7*g x := by
  simp only [column, sub_mul, sum_sub_distrib, p x, mul_ite, ite_mul, mul_zero, mul_one,
    zero_mul, sum_ite_eq, mem_univ, ite_true]
  ring

lemma Charged.sub_energy (p : Charged G a g) (h : G.IsSRGWith 99 14 1 2) (x : V) :
    ∑ i, (g i - column G x i) ^ 2 = (∑ i, g i ^ 2) + 23 - 4*a + 14*g x := by
  have e (i : V) : (g i - column G x i) ^ 2 =
      g i ^ 2 + column G x i ^ 2 - 2 * (column G x i * g i) := by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, column_energy h, p.dot_column x]
  ring

end Conway99.Shift
