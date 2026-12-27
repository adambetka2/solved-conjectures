module

public import Conway99.Statement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section ShiftCounts

variable (H : SimpleGraph (Fin 9 × ZMod 11)) [DecidableRel H.Adj]

def ShiftInvariant : Prop :=
  ∀ (c : ZMod 11) (a b : Fin 9) (i j : ZMod 11), H.Adj (a, i + c) (b, j + c) ↔ H.Adj (a, i) (b, j)

def shiftSet (a b : Fin 9) : Finset (ZMod 11) := univ.filter fun t => H.Adj (a, 0) (b, t)

def shiftCount (a b : Fin 9) : ℕ := (shiftSet H a b).card

variable {H}

theorem mem_shiftSet (a b : Fin 9) (t : ZMod 11) : t ∈ shiftSet H a b ↔ H.Adj (a, 0) (b, t) := by
  simp [shiftSet]

theorem adj_iff_sub_mem (hinv : ShiftInvariant H) (a b : Fin 9) (i j : ZMod 11) :
    H.Adj (a, i) (b, j) ↔ j - i ∈ shiftSet H a b := by
  have h := hinv i a b 0 (j - i)
  rw [zero_add, sub_add_cancel] at h
  rw [mem_shiftSet]
  exact h

theorem mem_shiftSet_neg (hinv : ShiftInvariant H) (a b : Fin 9) (t : ZMod 11) :
    t ∈ shiftSet H a b ↔ -t ∈ shiftSet H b a := by
  rw [mem_shiftSet, H.adj_comm, adj_iff_sub_mem hinv b a t 0, zero_sub]

theorem shiftCount_comm (hinv : ShiftInvariant H) (a b : Fin 9) :
    shiftCount H a b = shiftCount H b a := by
  unfold shiftCount
  refine Finset.card_bij (fun t _ => -t) ?_ ?_ ?_
  · intro t ht
    exact (mem_shiftSet_neg hinv a b t).mp ht
  · intro t₁ _ t₂ _ h
    exact neg_injective h
  · intro t ht
    refine ⟨-t, ?_, neg_neg t⟩
    rw [mem_shiftSet_neg hinv a b (-t), neg_neg]
    exact ht

theorem sum_shiftCount (hH : IsConway99 H) (a : Fin 9) : ∑ b, shiftCount H a b = 14 := by
  have h := hH.degree_eq (a, 0)
  unfold SimpleGraph.degree SimpleGraph.neighborFinset at h
  rw [Finset.card_filter, Fintype.sum_prod_type] at h
  rw [← h]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold shiftCount shiftSet
  rw [Finset.card_filter]

theorem card_common_add_adj (hH : IsConway99 H) (u w : Fin 9 × ZMod 11) :
    (H.commonNeighborFinset u w).card + (if H.Adj u w then 1 else 0) =
      2 + (if u = w then 12 else 0) := by
  by_cases huw : u = w
  · subst huw
    have h1 : H.commonNeighborFinset u u = H.neighborFinset u := by
      simp [SimpleGraph.commonNeighborFinset]
    have h2 := hH.degree_eq u
    unfold SimpleGraph.degree at h2
    rw [h1, h2]
    simp [H.not_adj_self]
  · by_cases hadj : H.Adj u w
    · rw [hH.card_commonNeighborFinset_adj hadj]
      simp [hadj, huw]
    · rw [hH.card_commonNeighborFinset_not_adj huw hadj]
      simp [hadj, huw]

theorem sum_boole_mem (S : Finset (ZMod 11)) :
    ∑ t : ZMod 11, (if t ∈ S then 1 else 0) = S.card := by
  rw [Finset.sum_boole]
  simp

theorem sum_card_common (hinv : ShiftInvariant H) (a b : Fin 9) :
    ∑ j : ZMod 11, (H.commonNeighborFinset (a, 0) (b, j)).card =
      ∑ c, shiftCount H a c * shiftCount H b c := by
  have key : ∀ j : ZMod 11, (H.commonNeighborFinset (a, 0) (b, j)).card =
      ∑ c : Fin 9, ∑ t : ZMod 11,
        (if t ∈ shiftSet H a c then 1 else 0) * (if t - j ∈ shiftSet H b c then 1 else 0) := by
    intro j
    have hset : H.commonNeighborFinset (a, 0) (b, j) =
        univ.filter fun x => H.Adj (a, 0) x ∧ H.Adj (b, j) x := by
      ext x
      simp
    rw [hset, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => ?_
    have e1 : H.Adj (a, 0) (c, t) ↔ t ∈ shiftSet H a c := (mem_shiftSet a c t).symm
    have e2 : H.Adj (b, j) (c, t) ↔ t - j ∈ shiftSet H b c := adj_iff_sub_mem hinv b c j t
    by_cases h1 : t ∈ shiftSet H a c <;> by_cases h2 : t - j ∈ shiftSet H b c <;>
      simp [h1, h2, e1, e2]
  simp_rw [key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ t : ZMod 11,
      ∑ j : ZMod 11, (if t ∈ shiftSet H a c then 1 else 0) *
        (if t - j ∈ shiftSet H b c then 1 else 0) =
      (if t ∈ shiftSet H a c then 1 else 0) * shiftCount H b c := by
    intro t
    rw [← Finset.mul_sum]
    congr 1
    have h := Equiv.sum_comp (Equiv.subLeft t)
      (fun j : ZMod 11 => if j ∈ shiftSet H b c then 1 else 0)
    simp only [Equiv.subLeft_apply] at h
    rw [h, sum_boole_mem]
    rfl
  simp_rw [hinner]
  rw [← Finset.sum_mul, sum_boole_mem]
  rfl

theorem shiftCount_quadratic (hH : IsConway99 H) (hinv : ShiftInvariant H) (a b : Fin 9) :
    ∑ c, shiftCount H a c * shiftCount H b c + shiftCount H a b = if a = b then 34 else 22 := by
  have h1 := sum_card_common hinv a b
  have h2 : ∑ j : ZMod 11, ((H.commonNeighborFinset (a, 0) (b, j)).card +
      (if H.Adj (a, 0) (b, j) then 1 else 0)) =
      ∑ j : ZMod 11, (2 + (if ((a, (0 : ZMod 11)) : Fin 9 × ZMod 11) = (b, j) then 12 else 0)) :=
    Finset.sum_congr rfl fun j _ => card_common_add_adj hH (a, 0) (b, j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1] at h2
  have h3 : ∑ j : ZMod 11, (if H.Adj (a, 0) (b, j) then 1 else 0) = shiftCount H a b := by
    unfold shiftCount shiftSet
    rw [Finset.card_filter]
  have h4 : ∑ _j : ZMod 11, 2 = 22 := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card]
    rfl
  have h5 : ∑ j : ZMod 11, (if ((a, (0 : ZMod 11)) : Fin 9 × ZMod 11) = (b, j) then 12 else 0) =
      if a = b then 12 else 0 := by
    by_cases hab : a = b
    · subst hab
      simp
    · simp [hab]
  rw [h3, h4, h5] at h2
  rw [h2]
  by_cases hab : a = b <;> simp [hab]

theorem zero_notMem_shiftSet (a : Fin 9) : (0 : ZMod 11) ∉ shiftSet H a a := by
  rw [mem_shiftSet]
  exact H.not_adj_self _

theorem shiftCount_self_le (hH : IsConway99 H) (hinv : ShiftInvariant H) (a : Fin 9) :
    shiftCount H a a ≤ 5 := by
  have h := shiftCount_quadratic hH hinv a a
  simp only [↓reduceIte] at h
  have hle : shiftCount H a a * shiftCount H a a ≤ ∑ c, shiftCount H a c * shiftCount H a c :=
    Finset.single_le_sum (f := fun c => shiftCount H a c * shiftCount H a c)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  nlinarith

theorem even_shiftCount_self (hinv : ShiftInvariant H) (a : Fin 9) :
    Even (shiftCount H a a) := by
  have hsum : ∑ t ∈ shiftSet H a a, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun t _ => -t) ?_ ?_ ?_ ?_
    · intro t _
      decide
    · intro t ht _ h
      have h2 : (2 : ZMod 11) * t = 0 := by
        have : t + t = 0 := by
          nth_rewrite 1 [← h]
          exact neg_add_cancel t
        rw [two_mul]
        exact this
      have ht0 : t = 0 := by
        have hunit : IsUnit (2 : ZMod 11) := by decide
        exact (hunit.mul_right_eq_zero).mp h2
      rw [ht0] at ht
      exact zero_notMem_shiftSet a ht
    · intro t ht
      exact (mem_shiftSet_neg hinv a a t).mp ht
    · intro t _
      exact neg_neg t
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  exact (ZMod.natCast_eq_zero_iff_even).mp hsum

theorem card_filter_sub_le (hinv : ShiftInvariant H) (a : Fin 9) (j : ZMod 11) :
    ((shiftSet H a a).filter fun t => t - j ∈ shiftSet H a a).card ≤
      (H.commonNeighborFinset (a, 0) (a, j)).card := by
  refine Finset.card_le_card_of_injOn (fun t => ((a, t) : Fin 9 × ZMod 11)) ?_ ?_
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_filter] at ht
    rw [Finset.mem_coe, SimpleGraph.mem_commonNeighborFinset]
    exact ⟨(mem_shiftSet a a t).mp ht.1, (adj_iff_sub_mem hinv a a j t).mpr ht.2⟩
  · intro t₁ _ t₂ _ h
    exact (Prod.mk.inj h).2

end ShiftCounts

end Conway99
