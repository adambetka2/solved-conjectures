module

public import Frankl.ProductSlices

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

noncomputable def gain (D G H E : Finset (Finset α)) : ℝ :=
  kernel E G + kernel E H - kernel E D

theorem Pieces.identity (h : Pieces D G H) (E : Finset (Finset α)) :
    gain D G H E = E.card * (splitCost G.card H.card - 2 *
      (G.card * (log (E ⊻ D).card - log (E ⊻ G).card) +
        H.card * (log (E ⊻ D).card - log (E ⊻ H).card))) := by
  unfold gain kernel splitCost
  rw [← h.add, Nat.cast_add]
  ring

theorem product_log (he : E.Nonempty) (hg : G.Nonempty) (hs : G ⊆ D) :
    0 ≤ log (E ⊻ D).card - log (E ⊻ G).card := by
  apply sub_nonneg.mpr
  apply log_le_log (Nat.cast_pos.mpr (card_pos.mpr (sups_nonempty.mpr ⟨he, hg⟩)))
  exact Nat.cast_le.mpr <| card_le_card <| sups_subset Subset.rfl hs

theorem Slice.bound (h : Slice D G H x) (he : E.Nonempty) :
    gain D G H E ≤ signMass E x * splitCost G.card H.card := by
  have hg := mem_blocks.mp h.left
  have hh := mem_blocks.mp h.right
  rw [h.identity, signMass]
  by_cases hx : x ∈ ground E
  · rw [ite_eq_left hx, two_mul (E.card : ℝ), add_sub_cancel_right]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact sub_le_self _ (mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (product_log he hg.2.1 hg.1))
      (mul_nonneg (Nat.cast_nonneg _) (product_log he hh.2.1 hh.1))))
  · rw [ite_eq_right hx, mul_zero, zero_sub, neg_mul, ← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have ha : (0 : ℝ) < (E ⊻ G).card :=
      Nat.cast_pos.mpr <| card_pos.mpr <| sups_nonempty.mpr ⟨he, hg.2.1⟩
    have hb : (0 : ℝ) < (E ⊻ H).card :=
      Nat.cast_pos.mpr <| card_pos.mpr <| sups_nonempty.mpr ⟨he, hh.2.1⟩
    have hv := split_log (Nat.cast_nonneg G.card) (Nat.cast_nonneg H.card)
      ha.le hb.le (fun _ => ha) (fun _ => hb)
    rw [h.separated hx, Nat.cast_add]
    linarith

theorem Slice.self (h : Slice D G H x) (hc : SupClosed (↑D : Set (Finset α))) :
    gain D G H D < signMass D x * splitCost G.card H.card := by
  have hh := mem_blocks.mp h.right
  have hg := mem_blocks.mp h.left
  obtain ⟨A, ha⟩ := hh.2.1
  have hd : D.Nonempty := ⟨_, hh.1 ha⟩
  have hx := mem_subset_ground (hh.1 ha) (h.upper _ ha)
  rw [h.identity, signMass, ite_eq_left hx, two_mul (D.card : ℝ), add_sub_cancel_right]
  apply mul_lt_mul_of_pos_left _ (Nat.cast_pos.mpr (card_pos.mpr hd))
  apply sub_lt_self
  apply mul_pos (by norm_num)
  apply add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (product_log hd hg.2.1 hg.1))
  have hp : (0 : ℝ) < H.card := Nat.cast_pos.mpr (card_pos.mpr hh.2.1)
  refine mul_pos hp (sub_pos.mpr ?_)
  rw [h.absorbs hc, sups_id hc]
  apply log_lt_log hp
  have := card_pos.mpr hg.2.1
  have := h.add
  exact Nat.cast_lt.mpr (by omega)

end Mixture

end Frankl
