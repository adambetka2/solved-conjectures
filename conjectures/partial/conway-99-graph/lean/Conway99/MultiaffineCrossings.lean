module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset MvPolynomial

section SignVectors

variable {ι : Type*}

def IsSignVector (ε : ι → ℝ) : Prop :=
  ∀ i, ε i = 1 ∨ ε i = -1

def signVector [DecidableEq ι] (s : Finset ι) (i : ι) : ℝ :=
  if i ∈ s then -1 else 1

def flipCoord [DecidableEq ι] (ε : ι → ℝ) (i : ι) : ι → ℝ :=
  Function.update ε i (-ε i)

lemma signVector_isSignVector [DecidableEq ι] (s : Finset ι) :
    IsSignVector (signVector s) := by
  intro i
  unfold signVector
  split_ifs <;> simp

lemma flipCoord_signVector [DecidableEq ι] (s : Finset ι) (i : ι) :
    flipCoord (signVector s) i = signVector (symmDiff s {i}) := by
  funext j
  by_cases h : j = i
  · subst h
    simp only [flipCoord, Function.update_self, signVector, Finset.mem_symmDiff,
      Finset.mem_singleton]
    by_cases hi : j ∈ s <;> simp [hi]
  · simp [flipCoord, signVector, Finset.mem_symmDiff, h]

def flipSetEquiv [DecidableEq ι] (i : ι) : Finset ι ≃ Finset ι where
  toFun s := symmDiff s {i}
  invFun s := symmDiff s {i}
  left_inv s := by simp
  right_inv s := by simp

@[simp]
lemma flipSetEquiv_apply [DecidableEq ι] (i : ι) (s : Finset ι) :
    flipSetEquiv i s = symmDiff s {i} := rfl

lemma flipCoord_self [DecidableEq ι] (ε : ι → ℝ) (i : ι) :
    flipCoord (flipCoord ε i) i = ε := by
  funext j
  by_cases h : j = i
  · subst h
    simp [flipCoord]
  · simp [flipCoord, h]

end SignVectors

section Multiaffine

def IsMultiaffine {ι R : Type*} [CommSemiring R] (p : MvPolynomial ι R) : Prop :=
  ∀ m ∈ p.support, ∀ i, m i ≤ 1

lemma isMultiaffine_zero {ι R : Type*} [CommSemiring R] :
    IsMultiaffine (0 : MvPolynomial ι R) := by
  intro m hm
  simp at hm

lemma isMultiaffine_add {ι R : Type*} [CommSemiring R] {p q : MvPolynomial ι R}
    (hp : IsMultiaffine p) (hq : IsMultiaffine q) : IsMultiaffine (p + q) := by
  classical
  intro m hm i
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hp m h i
  · exact hq m h i

lemma isMultiaffine_sum {ι α R : Type*} [CommSemiring R] (s : Finset α)
    (f : α → MvPolynomial ι R) (hf : ∀ a ∈ s, IsMultiaffine (f a)) :
    IsMultiaffine (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMultiaffine_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isMultiaffine_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma isMultiaffine_C_mul {ι R : Type*} [CommSemiring R] (r : R) {p : MvPolynomial ι R}
    (hp : IsMultiaffine p) : IsMultiaffine (C r * p) := by
  intro m hm i
  have hmem : m ∈ p.support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [MvPolynomial.coeff_C_mul] at hm
    intro h0
    apply hm
    rw [h0, mul_zero]
  exact hp m hmem i

lemma isMultiaffine_monomial {ι R : Type*} [CommSemiring R] {m : ι →₀ ℕ} (r : R)
    (hm : ∀ i, m i ≤ 1) : IsMultiaffine (monomial m r) := by
  classical
  intro n hn i
  have heq : n = m := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hn
    by_contra hne
    exact hn (by simp [hne])
  subst heq
  exact hm i

theorem euler_identity {ι R : Type*} [Fintype ι] [CommSemiring R]
    {p : MvPolynomial ι R} {d : ℕ} (hp : p.IsHomogeneous d) :
    ∑ i : ι, X i * pderiv i p = (d : MvPolynomial ι R) * p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp_rw [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i : ι, m i = d := by
    have hd := hp.degree_eq_sum_deg_support hm
    rw [hd]
    exact (Finset.sum_subset (Finset.subset_univ m.support)
      fun i _ hi => Finsupp.notMem_support_iff.mp hi).symm
  simp_rw [MvPolynomial.X_mul_pderiv_monomial, ← Finset.sum_smul, hdeg, nsmul_eq_mul]

theorem eval_euler_identity {ι : Type*} [Fintype ι] {p : MvPolynomial ι ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) (x : ι → ℝ) :
    ∑ i : ι, x i * eval x (pderiv i p) = (d : ℝ) * eval x p := by
  have h := congrArg (MvPolynomial.eval x) (euler_identity hp)
  simpa [map_sum, map_mul, eval_X] using h

lemma eval_monomial_flipCoord {ι : Type*} [DecidableEq ι] {m : ι →₀ ℕ} (r : ℝ)
    (x : ι → ℝ) (i : ι) (hi : m i ≤ 1) :
    eval x (monomial m r) - eval (flipCoord x i) (monomial m r) =
      2 * x i * eval x (pderiv i (monomial m r)) := by
  have hprod_ne : ∀ j ∈ m.support.erase i, (flipCoord x i j) ^ m j = (x j) ^ m j := by
    intro j hj
    rw [flipCoord, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with h0 | h1
  · have hnot : i ∉ m.support := by simp [h0]
    have hprod : ∏ j ∈ m.support, (flipCoord x i j) ^ m j = ∏ j ∈ m.support, (x j) ^ m j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := fun heq => hnot (heq ▸ hj)
      rw [flipCoord, Function.update_of_ne hne]
    rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, Finsupp.prod, Finsupp.prod, hprod,
      sub_self, MvPolynomial.pderiv_monomial, h0]
    simp
  · have hmem : i ∈ m.support := by simp [h1]
    have hprod : ∏ j ∈ m.support, (flipCoord x i j) ^ m j = -(∏ j ∈ m.support, (x j) ^ m j) := by
      rw [← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem,
        Finset.prod_congr rfl hprod_ne, flipCoord, Function.update_self, h1, pow_one, pow_one,
        neg_mul]
    have hderiv : x i * eval x (pderiv i (monomial m r)) = eval x (monomial m r) := by
      have h := congrArg (MvPolynomial.eval x) (MvPolynomial.X_mul_pderiv_monomial (i := i) (m := m) (r := r))
      simpa [map_mul, eval_X, h1] using h
    rw [mul_assoc, hderiv, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
      Finsupp.prod, Finsupp.prod, hprod]
    ring

theorem multiaffine_flip_diff {ι : Type*} [DecidableEq ι] {p : MvPolynomial ι ℝ}
    (hma : IsMultiaffine p) (x : ι → ℝ) (i : ι) :
    eval x p - eval (flipCoord x i) p = 2 * x i * eval x (pderiv i p) := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => eval_monomial_flipCoord (p.coeff m) x i (hma m hm i)

noncomputable def pivotalFlips {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : MvPolynomial ι ℝ) (ε : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i => eval ε p * eval (flipCoord ε i) p < 0

lemma sign_edge_pair {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (|a| - (if 0 < a then (1 : ℝ) else -1) * b) +
      (|b| - (if 0 < b then (1 : ℝ) else -1) * a) =
      if a * b < 0 then 2 * (|a| + |b|) else 0 := by
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos <;>
    rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
  · have hmul : ¬ a * b < 0 := not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos ha_neg.le hb_neg.le)
    simp only [not_lt.mpr ha_neg.le, not_lt.mpr hb_neg.le, ↓reduceIte, abs_of_neg ha_neg,
      abs_of_neg hb_neg, hmul]
    ring
  · have hmul : a * b < 0 := mul_neg_of_neg_of_pos ha_neg hb_pos
    simp only [not_lt.mpr ha_neg.le, hb_pos, ↓reduceIte, abs_of_neg ha_neg,
      abs_of_pos hb_pos, hmul]
    ring
  · have hmul : a * b < 0 := mul_neg_of_pos_of_neg ha_pos hb_neg
    simp only [ha_pos, not_lt.mpr hb_neg.le, ↓reduceIte, abs_of_pos ha_pos,
      abs_of_neg hb_neg, hmul]
    ring
  · have hmul : ¬ a * b < 0 := not_lt.mpr (mul_nonneg ha_pos.le hb_pos.le)
    simp only [ha_pos, hb_pos, ↓reduceIte, abs_of_pos ha_pos, abs_of_pos hb_pos, hmul]
    ring

theorem multiaffine_weighted_crossings {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : MvPolynomial ι ℝ} {d : ℕ}
    (hhom : p.IsHomogeneous d) (hma : IsMultiaffine p)
    (hnz : ∀ s : Finset ι, eval (signVector s) p ≠ 0) :
    ∑ s : Finset ι, |eval (signVector s) p| * ((pivotalFlips p (signVector s)).card : ℝ) =
      (d : ℝ) * ∑ s : Finset ι, |eval (signVector s) p| := by
  classical
  let v : Finset ι → ℝ := fun s => eval (signVector s) p
  let sg : Finset ι → ℝ := fun s => if 0 < v s then 1 else -1
  have hsg_mul : ∀ s : Finset ι, sg s * v s = |v s| := by
    intro s
    dsimp only [sg, v]
    rcases lt_or_gt_of_ne (hnz s) with h | h
    · simp [not_lt.mpr h.le, abs_of_neg h]
    · simp [h, abs_of_pos h]
  have hpoint : ∀ s : Finset ι,
      2 * (d : ℝ) * |v s| = ∑ i : ι, (|v s| - sg s * v (flipSetEquiv i s)) := by
    intro s
    have heul := eval_euler_identity hhom (signVector s)
    have hdiff : ∑ i : ι, (v s - v (flipSetEquiv i s)) = 2 * ((d : ℝ) * v s) := by
      rw [← heul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hd := multiaffine_flip_diff hma (signVector s) i
      rw [flipCoord_signVector] at hd
      dsimp only [v]
      rw [flipSetEquiv_apply]
      linarith
    have hmul := congrArg (fun t => sg s * t) hdiff
    rw [Finset.mul_sum] at hmul
    have hlhs : ∑ i : ι, sg s * (v s - v (flipSetEquiv i s)) =
        ∑ i : ι, (|v s| - sg s * v (flipSetEquiv i s)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_sub, hsg_mul s]
    rw [hlhs] at hmul
    have hrhs : sg s * (2 * ((d : ℝ) * v s)) = 2 * (d : ℝ) * |v s| := by
      calc sg s * (2 * ((d : ℝ) * v s)) = 2 * (d : ℝ) * (sg s * v s) := by ring
        _ = 2 * (d : ℝ) * |v s| := by rw [hsg_mul s]
    linarith
  have hcoord : ∀ i : ι,
      ∑ s : Finset ι, (|v s| - sg s * v (flipSetEquiv i s)) =
        2 * ∑ s : Finset ι, if v s * v (flipSetEquiv i s) < 0 then |v s| else 0 := by
    intro i
    let τ := flipSetEquiv i
    have hτ_inv : ∀ s, τ (τ s) = s := fun s => τ.left_inv s
    have hsum1 : ∑ s : Finset ι, (|v (τ s)| - sg (τ s) * v s) =
        ∑ s : Finset ι, (|v s| - sg s * v (τ s)) := by
      have h := Equiv.sum_comp τ (fun s => |v s| - sg s * v (τ s))
      simpa [hτ_inv] using h
    have hpair :
        2 * ∑ s : Finset ι, (|v s| - sg s * v (τ s)) =
          ∑ s : Finset ι, if v s * v (τ s) < 0 then 2 * (|v s| + |v (τ s)|) else 0 := by
      calc 2 * ∑ s : Finset ι, (|v s| - sg s * v (τ s))
          = ∑ s : Finset ι, (|v s| - sg s * v (τ s)) +
              ∑ s : Finset ι, (|v (τ s)| - sg (τ s) * v s) := by rw [hsum1]; ring
        _ = ∑ s : Finset ι, ((|v s| - sg s * v (τ s)) + (|v (τ s)| - sg (τ s) * v s)) := by
              rw [← Finset.sum_add_distrib]
        _ = ∑ s : Finset ι, if v s * v (τ s) < 0 then 2 * (|v s| + |v (τ s)|) else 0 := by
              refine Finset.sum_congr rfl fun s _ => ?_
              exact sign_edge_pair (hnz s) (hnz (τ s))
    have hsum2 :
        ∑ s : Finset ι, (if v s * v (τ s) < 0 then |v (τ s)| else 0) =
          ∑ s : Finset ι, (if v s * v (τ s) < 0 then |v s| else 0) := by
      have h := Equiv.sum_comp τ (fun s => if v s * v (τ s) < 0 then |v s| else 0)
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hτ_inv s, mul_comm (v (τ s)) (v s)]
    have hsplit :
        ∑ s : Finset ι, (if v s * v (τ s) < 0 then 2 * (|v s| + |v (τ s)|) else 0) =
          4 * ∑ s : Finset ι, if v s * v (τ s) < 0 then |v s| else 0 := by
      have h1 :
          ∑ s : Finset ι, (if v s * v (τ s) < 0 then 2 * (|v s| + |v (τ s)|) else 0) =
            2 * (∑ s : Finset ι, (if v s * v (τ s) < 0 then |v s| else 0) +
              ∑ s : Finset ι, (if v s * v (τ s) < 0 then |v (τ s)| else 0)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs <;> ring
      rw [h1, hsum2]
      ring
    linarith
  have htotal :
      2 * ((d : ℝ) * ∑ s : Finset ι, |v s|) =
        2 * ∑ s : Finset ι, |v s| * ((pivotalFlips p (signVector s)).card : ℝ) := by
    calc 2 * ((d : ℝ) * ∑ s : Finset ι, |v s|)
        = ∑ s : Finset ι, 2 * (d : ℝ) * |v s| := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ s : Finset ι, ∑ i : ι, (|v s| - sg s * v (flipSetEquiv i s)) :=
            Finset.sum_congr rfl fun s _ => hpoint s
      _ = ∑ i : ι, ∑ s : Finset ι, (|v s| - sg s * v (flipSetEquiv i s)) := Finset.sum_comm
      _ = ∑ i : ι, 2 * ∑ s : Finset ι, if v s * v (flipSetEquiv i s) < 0 then |v s| else 0 :=
            Finset.sum_congr rfl fun i _ => hcoord i
      _ = 2 * ∑ i : ι, ∑ s : Finset ι, if v s * v (flipSetEquiv i s) < 0 then |v s| else 0 := by
            rw [← Finset.mul_sum]
      _ = 2 * ∑ s : Finset ι, ∑ i : ι, if v s * v (flipSetEquiv i s) < 0 then |v s| else 0 := by
            rw [Finset.sum_comm]
      _ = 2 * ∑ s : Finset ι, |v s| * ((pivotalFlips p (signVector s)).card : ℝ) := by
            congr 1
            refine Finset.sum_congr rfl fun s _ => ?_
            have hfilt :
                ∑ i : ι, (if v s * v (flipSetEquiv i s) < 0 then |v s| else 0) =
                  ∑ _i ∈ pivotalFlips p (signVector s), |v s| := by
              rw [pivotalFlips, Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [v, flipSetEquiv_apply, flipCoord_signVector]
              exact if_congr Iff.rfl rfl rfl
            rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
  linarith

theorem exists_of_weighted_average_eq {α : Type*} [Fintype α] [Nonempty α]
    {w : α → ℝ} {c : α → ℕ} {d : ℕ}
    (hw : ∀ a, 0 < w a)
    (heq : ∑ a : α, w a * (c a : ℝ) = (d : ℝ) * ∑ a : α, w a) :
    ∃ a : α, d ≤ c a := by
  by_contra h
  push Not at h
  have hlt : ∑ a : α, w a * (c a : ℝ) < ∑ a : α, w a * (d : ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => ?_
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (h a)) (hw a)
  rw [← Finset.sum_mul, mul_comm] at hlt
  linarith

theorem exists_multiaffine_crossings {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : MvPolynomial ι ℝ} {d : ℕ}
    (hhom : p.IsHomogeneous d) (hma : IsMultiaffine p)
    (hnz : ∀ ε : ι → ℝ, IsSignVector ε → eval ε p ≠ 0) :
    ∃ ε : ι → ℝ, IsSignVector ε ∧ d ≤ (pivotalFlips p ε).card := by
  have hnz_set : ∀ s : Finset ι, eval (signVector s) p ≠ 0 := fun s =>
    hnz (signVector s) (signVector_isSignVector s)
  have hid := multiaffine_weighted_crossings hhom hma hnz_set
  obtain ⟨s, hs⟩ := exists_of_weighted_average_eq
    (fun s => abs_pos.mpr (hnz_set s)) hid
  exact ⟨signVector s, signVector_isSignVector s, hs⟩

end Multiaffine

end Conway99.Transport
