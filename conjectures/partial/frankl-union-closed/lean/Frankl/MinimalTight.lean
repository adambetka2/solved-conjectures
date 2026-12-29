module

public import Frankl.BlockCube

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

variable {T D E : Finset (Finset α)} {C : Finset α}

theorem minimal_tight (h : Tight F) (hn : ¬ BlockCube F) :
    ∃ G : Finset (Finset α), MinimalTight G ∧ G.card ≤ F.card := by
  classical
  have he : ∃ n : ℕ, ∃ G : Finset (Finset α), Tight G ∧ ¬ BlockCube G ∧ G.card = n :=
    ⟨_, F, h, hn, rfl⟩
  obtain ⟨G, hg, ht, hc⟩ := Nat.find_spec he
  refine ⟨G, ⟨hg, ht, ?_⟩, hc ▸ Nat.find_min' he ⟨F, h, hn, rfl⟩⟩
  intro U hu hh
  by_contra hb
  exact hu.not_ge (hc ▸ Nat.find_min' he ⟨U, hh, hb, rfl⟩)

theorem MinimalTight.half (h : MinimalTight F) :
    ∃ x ∈ ground F, 2 * degree F x = F.card := by
  have hn := card_pos.mpr h.nonempty
  have hw : (ground F).Nonempty := by
    by_contra hh
    have he : ∀ A ∈ F, A = ∅ := by
      intro A ha
      exact eq_empty_of_forall_notMem fun _ hx => hh ⟨_, mem_subset_ground ha hx⟩
    obtain ⟨A, ha⟩ := h.nonempty
    have hs : F.card ≤ 1 := card_le_one.mpr fun _ hl _ hm => (he _ hl).trans (he _ hm).symm
    apply h.defect
    refine ⟨he _ ha ▸ ha, fun y hy => (hh ⟨y, hy⟩).elim, ∅, empty_subset _, ?_, ?_, ?_⟩
    · exact ⟨by simp, by simp⟩
    · simp [ground, not_nonempty_iff_eq_empty.mp hh |>.symm]
    · simp only [card_empty, pow_zero]
      omega
  by_contra! hne
  have hs : ∀ i, 2 * degree F i < F.card := by
    intro i
    have := h.small i
    by_cases hi : i ∈ ground F
    · exact lt_of_le_of_ne this (hne _ hi)
    · rw [← degree_pos] at hi
      omega
  have hsize := (show Counterexample F from ⟨h.closed, hw, hs⟩).size
  obtain ⟨A, ha, hm⟩ := F.exists_min_image card h.nonempty
  have hc : SupClosed (↑(F.erase A) : Set (Finset α)) := by
    intro L hl M he
    obtain ⟨hne, hl⟩ := mem_erase.mp hl
    refine mem_erase.mpr ⟨?_, h.closed hl (mem_erase.mp he).2⟩
    change L ∪ M ≠ A
    intro heq
    exact hne (eq_of_subset_of_card_le (heq ▸ subset_union_left) (hm L hl))
  have he := card_erase_of_mem ha
  have hb : Tight (F.erase A) := by
    refine ⟨card_pos.mp (by omega), hc, ?_⟩
    intro y
    have := degree_mono (erase_subset A F) y
    have := hs y
    omega
  have hu := (h.smaller _ (card_erase_lt_of_mem ha) hb).1
  obtain ⟨he', hu⟩ := mem_erase.mp hu
  exact he' (eq_of_subset_of_card_le (empty_subset _) (hm _ hu))

theorem Counterexample.tight_witness (h : Counterexample F) :
    ∃ G : Finset (Finset α), MinimalTight G ∧ G.card < F.card := by
  have hn : F.Nonempty := card_pos.mp (by have := h.size; omega)
  have he : ¬ BlockCube F := by
    intro hc
    obtain ⟨x, hx⟩ := h.used
    exact (h.small x).ne (hc.2.1 x hx)
  obtain ⟨G, hg, hs⟩ := minimal_tight ⟨hn, h.closed, fun i => (h.small i).le⟩ he
  by_cases hh : G.card < F.card
  · exact ⟨G, hg, hh⟩
  have hm : MinimalTight F := ⟨⟨hn, h.closed, fun i => (h.small i).le⟩, he,
    fun D hD ht => hg.smaller D (by omega) ht⟩
  obtain ⟨x, _, hx⟩ := hm.half
  exact ((h.small x).ne hx).elim

end Frankl
