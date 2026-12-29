module

public import Frankl.MixtureMass

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

namespace Mixture

variable {D E H : Finset (Finset α)} {w v u : Finset (Finset α) → ℝ}

theorem Slice.separated (h : Slice D G H x) (hi : x ∉ ground E) :
    (E ⊻ D).card = (E ⊻ G).card + (E ⊻ H).card := by
  rw [← h.cover, sups_left]
  apply card_union_of_disjoint
  refine disjoint_left.mpr ?_
  intro R hl hu
  obtain ⟨A, ha, B, hb, rfl⟩ := mem_sups.mp hl
  obtain ⟨C, -, M, hm, he⟩ := mem_sups.mp hu
  have hx : x ∈ A ∪ B := he ▸ mem_union_right _ (h.upper _ hm)
  exact (mem_union.mp hx).elim (fun h => hi (mem_subset_ground ha h))
    (fun hx => h.lower (mem_subset_ground hb hx))

theorem Pieces.split_pos (h : Pieces D G H) : 0 < splitCost G.card H.card := by
  have hg : (0 : ℝ) < G.card := Nat.cast_pos.mpr (card_pos.mpr (mem_blocks.mp h.left).2.1)
  have hh : (0 : ℝ) < H.card := Nat.cast_pos.mpr (card_pos.mpr (mem_blocks.mp h.right).2.1)
  have ha := mul_lt_mul_of_pos_left (log_lt_log hg (lt_add_of_pos_right _ hh)) hg
  have hb := mul_lt_mul_of_pos_left (log_lt_log hh (lt_add_of_pos_left _ hg)) hh
  unfold splitCost
  linarith

end Mixture

end Frankl
