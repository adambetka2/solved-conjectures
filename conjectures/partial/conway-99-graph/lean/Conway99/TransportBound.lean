module

public import Conway99.PairPotential

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {P : V → V → ℤ} {a b : V} {c : ℤ}

omit [DecidableEq V] in
lemma change_row (h : G.IsSRGWith 99 14 1 2) (P : V → V → ℤ) (i : V) :
    ∑ j, change G P i j = (∑ k, edge G i k * loadAt P k) - 14 * loadAt P i := by
  unfold change loadAt
  rw [sum_comm]
  simp only [sum_sub_distrib,← mul_sum,degree h,← sum_mul]
  ring

lemma pair_divergence (h : G.IsSRGWith 99 14 1 2)
    (w : ∀ i, loadAt P i = c + 2 * pulse a b i) (i : V) :
    ∑ j, change G P i j = 2 * fanDiff G a b i - 28 * pulse a b i := by
  rw [change_row h]
  have e (k : V) : edge G i k * loadAt P k = edge G i k * c + 2 * (pulse a b k * edge G i k) := by
    rw [w]
    ring
  simp only [e,sum_add_distrib,← sum_mul,← mul_sum,degree h,pulse_sum]
  rw [w,fanDiff]
  ring

lemma fan_square (h : G.IsSRGWith 99 14 1 2) (n : a ≠ b) :
    ∑ i, fanDiff G a b i ^ 2 = 24 + 2 * edge G a b := by
  simp only [fanDiff,sub_sq]
  simp only [sq,mul_assoc,sum_sub_distrib,sum_add_distrib,← mul_sum,
    pair h,ite_eq_right n,ite_true,show edge G a a = 0 by simp [edge],
    show edge G b b = 0 by simp [edge]]
  ring

lemma pair_current (h : G.IsSRGWith 99 14 1 2) (n : a ≠ b)
    (w : ∀ i, loadAt P i = c + 2 * pulse a b i) :
    ∑ i, potential G a b i * (∑ j, change G P i j) = 160 + 8 * edge G a b := by
  let δ := edge G a b
  have E (i : V) : potential G a b i * (∑ j, change G P i j) =
      2 * fanDiff G a b i ^ 2 - (32 - 2*δ) * (pulse a b i * fanDiff G a b i) +
      (56 - 28*δ) * pulse a b i ^ 2 := by
    rw [potential,pair_divergence h w]
    unfold δ
    ring
  have p : ∑ i, pulse a b i * fanDiff G a b i = -2 * δ := by
    rw [pulse_sum,fanDiff,fanDiff,Rigidity.symm b a]
    unfold δ
    rw [show edge G a a = 0 by simp [edge],show edge G b b = 0 by simp [edge]]
    ring
  simp only [E,sum_add_distrib,sum_sub_distrib,← mul_sum,p,fan_square h n,pulse_square n]
  unfold δ
  have d : edge G a b ^ 2 = edge G a b := by unfold edge; split <;> simp
  nlinarith

theorem pair_bound (h : G.IsSRGWith 99 14 1 2) (t : Selection G P) (n : a ≠ b)
    (w : ∀ i, loadAt P i = c + 2 * pulse a b i) : 156 ≤ totalEnergy (change G P) := by
  have v := t.potential_bound n
  rw [pair_current h n w] at v
  have := (unit_edge G a b).1
  omega

theorem unsigned_bound (h : G.IsSRGWith 99 14 1 2) : UnsignedBound G := by
  intro P t n f
  by_contra! e
  have v := (t.variation_le h).trans_lt e
  rcases load_pair h (t.load_even h) (t.load_three h) v with ⟨_,p⟩|⟨a,b,l,_,p⟩
  · exact e.not_ge (uniform_bound h t n f p)
  have := pair_bound h t l p
  omega

theorem cut_bound (h : G.IsSRGWith 99 14 1 2) (t : Selection G P)
    (n : P ≠ 0) (f : P ≠ edge G) : 4 * 36 ≤ linkEnergy G P := by
  rw [← square_energy h t.weights]
  exact unsigned_bound h P t n f

theorem reversal_bound (h : G.IsSRGWith 99 14 1 2) (t : CycleOrientation G P) :
    4 * 36 ≤ linkEnergy G P := by
  rw [← square_energy h t.weights]
  exact signed_bound h P t

end Conway99.Transport
