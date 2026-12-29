module

public import Frankl.CrossBound

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

variable {S T : Finset α} {D E H : Finset (Finset α)} {m n k i j : ℕ}

theorem Counterexample.absorbing_pair (h : Counterexample F) :
    ∃ G H : Finset (Finset α), CrossPair G H ∧ G ⊻ H ⊆ H ∧ H.card < G.card ∧
      (∀ y, degree G y + degree H y ≤ H.card) := by
  obtain ⟨x, hx, hm⟩ := exists_max_image (ground F) (degree F) h.used
  have hs := h.small x
  obtain ⟨G, H, hh, he⟩ := Mixture.slice_exists h.closed hx (by omega)
  have hc : H.card < G.card := by have := hh.add; omega
  have hb (y : α) : degree G y + degree H y ≤ H.card := by
    have hu : degree G y + degree H y = degree F y := by
      unfold degree
      rw [← hh.cover, filter_union, card_union_of_disjoint
        (hh.disjoint.mono (filter_subset _ _) (filter_subset _ _))]
    rw [hu, he]
    rcases Nat.eq_zero_or_pos (degree F y) with h₀ | hp
    · omega
    · exact hm _ (degree_pos.mp hp)
  obtain ⟨hg', hg, hgc⟩ := Mixture.mem_blocks.mp hh.left
  obtain ⟨-, hu, huc⟩ := Mixture.mem_blocks.mp hh.right
  refine ⟨G, H, ⟨hg, hu, hgc, huc, ?_⟩, ?_, hc, hb⟩
  · intro y
    calc
      _ ≤ G.card * degree G y + G.card * degree H y :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hc.le) _
      _ ≤ _ := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (hb y)
  · exact (sups_subset hg' (Subset.refl _)).trans (hh.absorbs h.closed).subset

theorem AbsorptionCriterion.conjecture (h : AbsorptionCriterion.{u}) : Conjecture.{u} := by
  apply conjecture_iff.mpr
  intro β _ D hc
  obtain ⟨G, H, hg, hu, hl, -⟩ := hc.toCounterexample.absorbing_pair
  exact hl.not_ge (h _ _ _ hg hu)

theorem conjecture_iff_cross : Conjecture.{u} ↔ CrossCriterion.{u} :=
  ⟨fun h => h.pair.cross, fun h => h.absorption.conjecture⟩

theorem conjecture_iff_absorption : Conjecture.{u} ↔ AbsorptionCriterion.{u} :=
  ⟨fun h => h.pair.cross.absorption, AbsorptionCriterion.conjecture⟩

theorem EqualPair.cross (h : EqualPair F G) : CrossPair F G := by
  refine ⟨h.left, h.right, h.first, h.second, fun x => ?_⟩
  rw [← h.size, ← Nat.mul_add]
  apply Nat.mul_le_mul_left
  by_cases hx : x ∈ ground F ∪ ground G
  · exact (h.equal x hx).le
  · simp only [mem_union, ← degree_pos] at hx
    omega

theorem CrossCriterion.equal (h : CrossCriterion.{u}) : EqualCriterion.{u} := by
  intro β _ D E hc
  have he := h _ D E hc.cross
  rw [← hc.size, ← sq] at he
  by_contra! hh
  exact he.not_gt (Nat.pow_lt_pow_left hh (by norm_num))

end Frankl
