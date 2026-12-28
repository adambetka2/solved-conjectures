module

public import Conway99.LoadPair

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {P : V → V → ℤ} {a b i j : V}

def fanDiff (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (a b i : V) :=
  edge G i a - edge G i b

def potential (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (a b i : V) :=
  fanDiff G a b i - (2 - edge G a b) * pulse a b i

omit [Fintype V] [DecidableEq V] in
lemma unit_edge (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    0 ≤ edge G i j ∧ edge G i j ≤ 1 := by unfold edge; split <;> simp

omit [Fintype V] in
lemma potential_left (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (n : a ≠ b) :
    potential G a b a = -2 := by
  simp [potential,fanDiff,edge,pulse,mark,n]
  ring

omit [Fintype V] in
lemma potential_right (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (n : a ≠ b) :
    potential G a b b = 2 := by
  unfold potential fanDiff
  rw [Rigidity.symm b a]
  simp [pulse,mark,n.symm,show edge G b b = 0 by simp [edge]]

omit [Fintype V] in
lemma potential_other (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : i ≠ a) (y : i ≠ b) :
    potential G a b i = edge G i a - edge G i b := by
  simp [potential,fanDiff,pulse,mark,x,y]

omit [Fintype V] in
lemma potential_diff (n : a ≠ b) (e : ¬ G.Adj i j) :
    potential G a b i - potential G a b j ≤ 2 ∨
    (potential G a b i - potential G a b j = 4 ∧ pulse a b i ^ 2 = 1 ∧ pulse a b j ^ 2 = 1) := by
  have B (x : V) : -2 ≤ potential G a b x ∧ potential G a b x ≤ 2 := by
    by_cases p : x = a
    · simp [p,potential_left G n]
    by_cases q : x = b
    · simp [q,potential_right G n]
    rw [potential_other G p q]
    obtain ⟨_,_⟩ := unit_edge G x a
    obtain ⟨_,_⟩ := unit_edge G x b
    omega
  by_cases ia : i = a
  · rw [ia,potential_left G n]
    left
    have := B j
    omega
  by_cases jb : j = b
  · rw [jb,potential_right G n]
    left
    have := B i
    omega
  by_cases ib : i = b
  · subst i
    rw [potential_right G n]
    by_cases ja : j = a
    · subst j
      right
      simp [potential_left G n,pulse,mark,n,n.symm]
    rw [potential_other G ja jb,show edge G j b = 0 by simp [edge,show ¬ G.Adj j b from fun f => e f.symm]]
    left
    have := unit_edge G j a
    omega
  rw [potential_other G ia ib]
  left
  have := unit_edge G i b
  by_cases ja : j = a
  · subst j
    rw [potential_left G n,show edge G i a = 0 by simp [edge,e]]
    omega
  rw [potential_other G ja jb]
  have := unit_edge G i a
  have := unit_edge G j a
  have := unit_edge G j b
  omega

omit [Fintype V] in
lemma potential_product (n : a ≠ b) (e : ¬ G.Adj i j) (z : ℤ) :
    (potential G a b i - potential G a b j) * z ≤
      2 * z ^ 2 + 2 * pulse a b i ^ 2 * pulse a b j ^ 2 := by
  have r : 0 ≤ 2 * pulse a b i ^ 2 * pulse a b j ^ 2 := by positivity
  rcases le_total 0 z with p|p
  · rcases potential_diff n e with q|⟨q,f,g⟩
    · nlinarith [mul_le_mul_of_nonneg_right q p,Int.le_self_sq z]
    rw [q,f,g]
    nlinarith [sq_nonneg (z-1)]
  rcases potential_diff n (show ¬ G.Adj j i from fun f => e f.symm) with q|⟨q,f,g⟩
  · nlinarith [mul_le_mul_of_nonpos_right q p,Int.le_self_sq (-z)]
  nlinarith [congrArg (fun w => w*z) q,sq_nonneg (z+1)]

omit [DecidableRel G.Adj] in
lemma pulse_sum (a b : V) (f : V → ℤ) :
    ∑ i, pulse a b i * f i = f a - f b := by
  simp only [pulse,sub_mul,sum_sub_distrib,sum_mark,sum_singleton]

omit [DecidableRel G.Adj] in
lemma pulse_square (n : a ≠ b) : ∑ i, pulse a b i ^ 2 = 2 := by
  simp only [sq,pulse_sum]
  simp [pulse,mark,n,n.symm]

lemma Selection.potential_bound (t : Selection G P) (n : a ≠ b) :
    ∑ i, potential G a b i * (∑ j, change G P i j) ≤ totalEnergy (change G P) + 4 := by
  let K := change G P
  let f := potential G a b
  have q (i j : V) : (f i - f j) * K i j ≤ 2 * K i j ^ 2 +
      2 * pulse a b i ^ 2 * pulse a b j ^ 2 := by
    by_cases e : G.Adj i j
    · rw [show K i j = 0 from t.weights.edge_zero e,mul_zero]
      positivity
    exact potential_product n e _
  have s := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => q i j))
  have g : (∑ i, ∑ j, f j * K i j) = -(∑ i, f i * (∑ j, K i j)) := by
    rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum,show (∑ j, K j i) = -(∑ j, K i j) by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by simpa [K] using t.skew j i]
    ring
  simp only [sub_mul,sum_sub_distrib,sum_add_distrib,← mul_sum,pulse_square n,g] at s
  change (∑ i, f i * (∑ j, K i j)) ≤ (∑ i, ∑ j, K i j ^ 2) + 4
  simp only [← sum_mul,← mul_sum,pulse_square n] at s
  linarith

end Conway99.Transport
