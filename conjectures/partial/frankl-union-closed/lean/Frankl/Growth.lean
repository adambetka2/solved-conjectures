module

public import Frankl.Reduction
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open Finset

namespace Frankl

universe u v

variable {α : Type u} [DecidableEq α] {ι : Type v} {I : Finset ι}
    {a b : ι → Finset α} {S : Finset α}

def omissions (I : Finset ι) (a : ι → Finset α) (x : α) : ℕ :=
  (I.filter fun i => x ∉ a i).card

def joins (a : ι → Finset α) (ij : ι × ι) := a ij.1 ∪ a ij.2

theorem omissions_joins (I : Finset ι) (a : ι → Finset α) (x : α) :
    omissions (I ×ˢ I) (joins a) x = omissions I a x * omissions I a x := by
  unfold omissions
  rw [← card_product]
  apply congrArg card
  ext ⟨i, j⟩
  simp only [mem_filter, mem_product, joins, mem_union]
  tauto

theorem omissions_anti (hab : ∀ i ∈ I, a i ⊆ b i) (x : α) : omissions I b x ≤ omissions I a x := by
  apply card_le_card
  intro i hi
  obtain ⟨hi', hx⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi', fun h => hx (hab i hi' h)⟩

theorem omissions_width (hab : ∀ i ∈ I, a i ⊆ b i) (hS : ∀ i ∈ I, b i ⊆ S) :
    ∑ i ∈ I, (b i \ a i).card = ∑ x ∈ S, (omissions I a x - omissions I b x) := by
  classical
  have he : ∀ x, omissions I a x - omissions I b x = (I.filter fun i => x ∈ b i \ a i).card := by
    intro x
    have hs : (I.filter fun i => x ∉ b i) ⊆ (I.filter fun i => x ∉ a i) := by
      intro i hi
      obtain ⟨hi', hx⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi', fun h => hx (hab i hi' h)⟩
    unfold omissions
    rw [← card_sdiff_of_subset hs]
    apply congrArg card
    ext i
    simp only [mem_filter, mem_sdiff]
    tauto
  calc
    _ = ∑ i ∈ I, ∑ x ∈ S, if x ∈ b i \ a i then 1 else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_boole, Nat.cast_id]
      congr 1
      ext x
      exact ⟨fun hx => mem_filter.mpr ⟨hS i hi (mem_sdiff.mp hx).1, hx⟩, fun hx =>
        (mem_filter.mp hx).2⟩
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_boole, Nat.cast_id, he x]

theorem square_width (hab : ∀ i ∈ I, a i ⊆ b i) (hS : ∀ i ∈ I, b i ⊆ S) :
    ∑ i ∈ I, ∑ j ∈ I, ((b i ∪ b j) \ (a i ∪ a j)).card =
    ∑ x ∈ S, (omissions I a x + omissions I b x) * (omissions I a x - omissions I b x) := by
  have hsub : ∀ k ∈ I ×ˢ I, joins a k ⊆ joins b k := by
    rintro ⟨i,j⟩ hk
    exact union_subset_union (hab i (mem_product.mp hk).1) (hab j (mem_product.mp hk).2)
  have hsup : ∀ k ∈ I ×ˢ I, joins b k ⊆ S := by
    rintro ⟨i,j⟩ hk
    exact union_subset (hS i (mem_product.mp hk).1) (hS j (mem_product.mp hk).2)
  have he := omissions_width hsub hsup
  rw [sum_product] at he
  simp only [omissions_joins, Nat.mul_self_sub_mul_self_eq] at he
  exact he

theorem growth (hab : ∀ i ∈ I, a i ⊆ b i) (hS : ∀ i ∈ I, b i ⊆ S) {q : ℕ}
    (hq : ∀ x ∈ S, omissions I b x < omissions I a x → q ≤ omissions I a x + omissions I b x) :
    q * (∑ i ∈ I, (b i \ a i).card) ≤
      ∑ i ∈ I, ∑ j ∈ I, ((b i ∪ b j) \ (a i ∪ a j)).card := by
  rw [square_width hab hS, omissions_width hab hS, mul_sum]
  apply sum_le_sum
  intro x hx
  by_cases hv : omissions I b x < omissions I a x
  · exact Nat.mul_le_mul_right _ (hq x hx hv)
  · rw [Nat.sub_eq_zero_of_le (le_of_not_gt hv), Nat.mul_zero, Nat.mul_zero]

theorem expansion (hab : ∀ i ∈ I, a i ⊆ b i) (hS : ∀ i ∈ I, b i ⊆ S)
    (hpos : 0 < ∑ i ∈ I, (b i \ a i).card)
    (hq : ∀ x ∈ S, omissions I b x < omissions I a x → I.card < omissions I a x + omissions I b x) :
    I.card * (∑ i ∈ I, (b i \ a i).card) <
      ∑ i ∈ I, ∑ j ∈ I, ((b i ∪ b j) \ (a i ∪ a j)).card :=
  lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpos) (growth hab hS hq)

end Frankl
