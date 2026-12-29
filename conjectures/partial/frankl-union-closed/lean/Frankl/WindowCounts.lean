module

public import Frankl.WindowMasks

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

namespace Window


variable {α : Type} [DecidableEq α] [Fintype α] {L H : Finset α}

def lower (α : Type) [DecidableEq α] [Fintype α] :=
  (univ : Finset α).powerset.erase univ

theorem lower_mem : L ∈ lower α ↔ L ≠ univ := by simp [lower]

theorem lower_card (α : Type) [DecidableEq α] [Fintype α] :
    (lower α).card = 2 ^ Fintype.card α - 1 := by
  rw [lower, card_erase_of_mem (by simp), card_powerset, card_univ]

omit [Fintype α] in
theorem through (i : α) (hi : i ∈ H) (h : L ⊆ H) :
    degree (Icc L H) i = 2 ^ (H.card - (insert i L).card) := by
  have he : (Icc L H).filter (fun A => i ∈ A) = Icc (insert i L) H := by
    ext A
    simp only [mem_filter, mem_Icc, insert_subset_iff]
    tauto
  rw [degree, he, card_Icc_finset (insert_subset hi h)]

theorem lower_degree (i : α) :
    degree (lower α) i = 2 ^ (Fintype.card α - 1) - 1 := by
  have he : (univ : Finset α).powerset = Icc ∅ univ := by ext; simp
  rw [degree, lower, filter_erase, card_erase_of_mem (by simp), he, ← degree,
    through i (mem_univ i) (empty_subset _)]
  simp

def box (j : Z) := Icc (pos j) (upper j)

theorem box_card (j : Z) : (box j).card = 2 ^ 97 := by
  rw [box, card_Icc_finset (masks j).1, (masks j).2.1]

theorem box_degree (i : P) (j : Z) : degree (box j) i = weight i j * 2 ^ 96 := by
  have hh := (masks j).1
  have he := (masks j).2.1
  by_cases hp : i ∈ pos j
  · rw [box, through i (hh hp) hh, insert_eq_of_mem hp, he, weight]
    norm_num [hp]
  by_cases hn : i ∈ neg j
  · have hm : (box j).filter (fun A => i ∈ A) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro A ha
      obtain ⟨hb, hi⟩ := mem_filter.mp ha
      exact (mem_sdiff.mp ((mem_Icc.mp hb).2 hi)).2 hn
    simp [weight, hp, hn, degree, hm]
  · have hi : i ∈ upper j := mem_sdiff.mpr ⟨mem_univ _, hn⟩
    rw [box, through i hi hh, card_insert_of_notMem hp, weight]
    simp only [hp, hn, ite_false, one_mul]
    congr 1
    omega

end Window

end Frankl
