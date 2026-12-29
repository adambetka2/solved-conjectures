module

public import Frankl.LogSums
public import Frankl.Shadow
public import Mathlib.Data.Finset.Interval

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

theorem total_step (F : Finset (Finset α)) (x : α) :
    (∑ A ∈ F, (A.card : ℝ)) =
    (∑ A ∈ F.memberSubfamily x, (A.card : ℝ)) + (F.memberSubfamily x).card +
      ∑ A ∈ F.nonMemberSubfamily x, (A.card : ℝ) := by
  have hn := fun A (ha : A ∈ F.memberSubfamily x) => (mem_memberSubfamily.mp ha).2
  have hi : Set.InjOn (insert x) (↑(F.memberSubfamily x) : Set (Finset α)) := by
    intro A ha B hb h
    simpa only [erase_insert (hn _ ha), erase_insert (hn _ hb)] using
      congrArg (fun L : Finset α => L.erase x) h
  rw [← sum_filter_add_sum_filter_not F (fun A => x ∈ A),
    ← image_insert_memberSubfamily, sum_image hi]
  congr 1
  calc
    _ = ∑ A ∈ F.memberSubfamily x, ((A.card : ℝ) + 1) := by
      apply sum_congr rfl
      intro A ha
      rw [card_insert_of_notMem (hn _ ha)]
      push_cast
      rfl
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]

theorem lower_average (h : IsLowerSet (↑F : Set (Finset α))) :
    2 * (∑ A ∈ F, (A.card : ℝ)) * log 2 ≤ F.card * log F.card := by
  suffices ∀ W : Finset α, ∀ G : Finset (Finset α), IsLowerSet (↑G : Set (Finset α)) →
      (∀ B ∈ G, B ⊆ W) →
      2 * (∑ A ∈ G, (A.card : ℝ)) * log 2 ≤ G.card * log G.card from
    this (ground F) F h (fun _ ha => mem_subset_ground ha)
  intro W
  induction W using Finset.induction with
  | empty =>
    intro G _ hg
    have hz : (∑ A ∈ G, (A.card : ℝ)) = 0 := by
      apply sum_eq_zero
      intro A ha
      simp [subset_empty.mp (hg _ ha)]
    rw [hz, mul_zero, zero_mul]
    by_cases he : G.card = 0
    · simp [he]
    · have hpos : (1 : ℝ) ≤ G.card := by exact_mod_cast Nat.pos_of_ne_zero he
      exact mul_nonneg (by positivity) (log_nonneg hpos)
  | insert x W _ ih =>
    intro G hl hg
    have h₀ := ih (G.nonMemberSubfamily x) hl.nonMemberSubfamily (by
      intro B hb
      obtain ⟨hb', hxB⟩ := mem_nonMemberSubfamily.mp hb
      exact (subset_insert_iff_of_notMem hxB).mp (hg _ hb'))
    have h₁ := ih (G.memberSubfamily x) hl.memberSubfamily (by
      intro B hb
      obtain ⟨hb', hxB⟩ := mem_memberSubfamily.mp hb
      exact (subset_insert_iff_of_notMem hxB).mp ((subset_insert x B).trans (hg _ hb')))
    have hle : ((G.memberSubfamily x).card : ℝ) ≤ (G.nonMemberSubfamily x).card := by
      exact_mod_cast card_le_card (hl.memberSubfamily_subset_nonMemberSubfamily (a := x))
    have hh := split_lower (by positivity) hle
    have hsum : ((G.nonMemberSubfamily x).card : ℝ) + (G.memberSubfamily x).card = G.card := by
      rw [add_comm, ← Nat.cast_add, card_memberSubfamily_add_card_nonMemberSubfamily]
    rw [splitCost, hsum] at hh
    rw [total_step G x]
    linarith

end Frankl
