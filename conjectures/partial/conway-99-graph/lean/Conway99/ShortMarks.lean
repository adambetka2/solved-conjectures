module

public import Conway99.SecondShift
public import Conway99.NegativeSites

@[expose] public section
set_option autoImplicit false

namespace Conway99.Shift

open Finset Matrix Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {P N : Finset V} {a : ℤ} {f g : V → ℤ} {x y : V}

omit [Fintype V] [DecidableEq V] in
lemma residue (q : ∀ i j, (9 : ℤ) ∣ f i - f j) (r : ∃ i, ¬ (9 : ℤ) ∣ f i) :
    ∃ (s a : ℤ) (g : V → ℤ), (s = 1 ∨ s = -1) ∧ (1 ≤ a ∧ a ≤ 4) ∧
      ∀ i, s * f i = a - 9 * g i := by
  obtain ⟨i,n⟩ := r
  let b := (f i + 4) % 9 - 4
  have t (j : V) : (9 : ℤ) ∣ b - f j := by
    have := q i j
    unfold b
    omega
  by_cases e : b > 0
  · refine ⟨1,b,fun j => (b - f j) / 9,.inl rfl,by unfold b at *; omega,?_⟩
    intro j
    have := t j
    dsimp only
    omega
  refine ⟨-1,-b,fun j => -((b - f j) / 9),.inr rfl,by unfold b at *; omega,?_⟩
  intro j
  have := t j
  dsimp only
  omega

omit [DecidableEq V] in
lemma representation (h : G.IsSRGWith 99 14 1 2) (p : Charged G 0 f)
    (q : ∀ i j, (9 : ℤ) ∣ f i - f j) (r : ∃ i, ¬ (9 : ℤ) ∣ f i)
    (m : ∑ i, f i ^ 2 ≤ 1764) :
    ∃ (s a : ℤ) (g : V → ℤ), (s = 1 ∨ s = -1) ∧ (∀ i, s * f i = a - 9 * g i) ∧
      Charged G a g ∧ (a = 1 ∨ a = 2) ∧
      (∑ i, f i ^ 2) = 81 * (∑ i, g i ^ 2) - 99*a^2 := by
  obtain ⟨s,a,g,b,c,d⟩ := residue q r
  have u : Charged G a g := by
    intro x
    have k : ∑ y, edge G x y * (s * f y) = s * (∑ y, edge G x y * f y) := by
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
    rw [p x] at k
    conv_lhs at k => simp only [d, mul_sub, sum_sub_distrib, ← sum_mul, degree h,
      show ∀ y, edge G x y * (9 * g y) = 9 * (edge G x y * g y) from fun y => by ring, ← mul_sum]
    linarith [d x]
  have v : ∑ i, f i ^ 2 = 81 * (∑ i, g i ^ 2) - 99*a^2 := by
    have w (i : V) : f i ^ 2 = 81 * (g i ^ 2) - (18*a)*g i + a^2 := by
      have j := congrArg (· ^ 2) (d i)
      rcases b with rfl|rfl <;> nlinarith
    simp only [w, sum_add_distrib, sum_sub_distrib, ← mul_sum, u.sum h, sum_const,
      card_univ, h.card, nsmul_eq_mul]
    norm_num
    ring
  refine ⟨s,a,g,b,d,u,?_,v⟩
  by_contra! e
  have j : 3 ≤ a := by omega
  nlinarith [u.rounding h, c.2]

theorem below_marks (h : G.IsSRGWith 99 14 1 2) (p : Charged G 0 f)
    (q : ∀ i j, (9 : ℤ) ∣ f i - f j) (r : ∃ i, ¬ (9 : ℤ) ∣ f i)
    (m : ∑ i, f i ^ 2 < 1764) :
    ∃ (s a : ℤ) (g : V → ℤ) (P N : Finset V), (s = 1 ∨ s = -1) ∧
      (∀ i, s * f i = a - 9 * g i) ∧ Charged G a g ∧ Sides g P N ∧ pattern G a P N := by
  obtain ⟨s,a,g,b,d,u,e,v⟩ := representation h p q r m.le
  suffices w : ∃ P N : Finset V, Sides g P N ∧ pattern G a P N by
    obtain ⟨P,N,j,k⟩ := w
    exact ⟨s,a,g,P,N,b,d,u,j,k⟩
  rcases e with rfl|rfl
  · norm_num at v
    exact below_one h u (by omega)
  · norm_num at v
    exact below_two h u (by omega)

theorem at_marks (h : G.IsSRGWith 99 14 1 2) (p : Charged G 0 f)
    (q : ∀ i j, (9 : ℤ) ∣ f i - f j) (m : ∑ i, f i ^ 2 = 1764) :
    ∃ (s : ℤ) (g : V → ℤ), (s = 1 ∨ s = -1) ∧
      (∀ i, s * f i = 1 - 9 * g i) ∧ Charged G 1 g ∧
      ((∃ P N : Finset V, Sides g P N ∧ P.card = 17 ∧ N.card = 6 ∧ mass G N N ≤ 2) ∨
       (∃ i : V, Charged G 0 (g - column G i) ∧
        (g = column G i ∨ ∑ j, (g j - column G i j) ^ 2 = 14))) := by
  have r : ∃ i, ¬ (9 : ℤ) ∣ f i := by
    by_contra! e
    have w : (81 : ℤ) ∣ ∑ i, f i ^ 2 := by
      refine dvd_sum fun i _ => ?_
      simpa using pow_dvd_pow_of_dvd (e i) 2
    rw [m] at w
    omega
  obtain ⟨s,a,g,b,d,u,e,v⟩ := representation h p q r m.le
  rcases e with rfl|rfl
  · norm_num at v
    exact ⟨s,g,b,d,u,at_one h u (by omega)⟩
  norm_num at v
  omega

end Conway99.Shift
