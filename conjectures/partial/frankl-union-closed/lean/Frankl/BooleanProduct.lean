module

public import Frankl.BooleanTrace

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

variable {S T P Q : Finset α} {D E H : Finset (Finset α)}

noncomputable def absence (D : Finset (Finset α)) (x : α) : ℝ :=
  ((D.card : ℝ) - degree D x) / D.card * log 2

noncomputable def price (D : Finset (Finset α)) (P : Finset α) : ℝ :=
  ∑ x ∈ P, absence D x

theorem absent_price (hd : D.Nonempty) (hx : x ∈ P) (hn : x ∉ ground D) :
    price D P = log 2 + price D (P.erase x) := by
  have hp : (D.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr hd)).ne'
  have he : degree D x = 0 := Nat.eq_zero_of_not_pos fun h => hn (degree_pos.mp h)
  rw [price, price, ← add_sum_erase _ _ hx]
  simp [absence, he, hp]

theorem price_split (h : Mixture.Pieces D G H) (he : G.card = H.card) (Q : Finset α) :
    price G Q + price H Q = 2 * price D Q := by
  unfold price
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hd : degree G x + degree H x = degree D x := by
    unfold degree
    rw [← h.cover, filter_union, card_union_of_disjoint
      (h.disjoint.mono (filter_subset _ _) (filter_subset _ _))]
  have hh : (H.card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr <| card_pos.mpr (Mixture.mem_blocks.mp h.right).2.1).ne'
  unfold absence
  rw [← h.add, ← hd, he, Nat.cast_add, Nat.cast_add, ← two_mul]
  field_simp
  ring

theorem BooleanTrace.price_half (h : BooleanTrace E Q) (hp : P ⊆ ground E)
    (hm : ∀ L ∈ E, B ⊆ L) :
    2 * price E P ≤ (↑(P \ B).card : ℝ) * log 2 := by
  have hx : (0 : ℝ) < E.card := Nat.cast_pos.mpr (card_pos.mpr h.full.nonempty)
  have he :
      ∑ x ∈ P, 2 * absence E x ≤ ∑ x ∈ P, if x ∉ B then log 2 else 0 := by
    refine sum_le_sum fun x hxp => ?_
    by_cases hxb : x ∈ B
    · have hq : degree E x = E.card := card_filter_eq_iff.mpr (fun L hl => hm L hl hxb)
      simp [absence, hq, hxb]
    · rw [ite_eq_left hxb, absence, ← mul_assoc, ← mul_div_assoc]
      have hd : (E.card : ℝ) ≤ 2 * degree E x := by exact_mod_cast h.abundant (hp hxp)
      have hh : 2 * ((E.card : ℝ) - degree E x) / E.card ≤ 1 :=
        (div_le_iff₀ hx).mpr (by linarith)
      exact mul_le_of_le_one_left (log_nonneg (by norm_num)) hh
  have hi : P.filter (fun x => x ∉ B) = P \ B := by ext; simp
  rwa [← mul_sum, ← sum_filter, hi, sum_const, nsmul_eq_mul] at he

theorem price_card (h : D.Shatters P) (hb : B ∈ E) :
    (↑(P \ B).card : ℝ) * log 2 ≤ log (D ⊻ E).card := by
  have hs : (D ⊻ E).Shatters (P \ B) := by
    intro A ha
    obtain ⟨L, hl, he⟩ := h.mono_right sdiff_subset ha
    refine ⟨L ∪ B, mem_sups.mpr ⟨L, hl, B, hb, rfl⟩, ?_⟩
    rw [inter_union_distrib_left, he, disjoint_iff_inter_eq_empty.mp sdiff_disjoint, union_empty]
  have hv : (2 : ℝ) ^ (P \ B).card ≤ (D ⊻ E).card := by exact_mod_cast shatter_size hs
  simpa only [log_pow] using log_le_log (by positivity) hv

theorem shared_price (h : BooleanTrace D P) (k : BooleanTrace E Q) (hp : P ⊆ ground E) :
    2 * price E P ≤ log (D ⊻ E).card := by
  obtain ⟨B, hb, hm⟩ := k.least
  exact (k.price_half hp hm).trans (price_card h.full hb)

theorem split_price (h : BooleanTrace D P) (k : BooleanTrace E Q)
    (hx : x ∈ P) (hn : x ∉ ground E)
    (ih : ∀ G, BooleanTrace G (P.erase x) →
      price E (P.erase x) + price G Q ≤ log (G ⊻ E).card) :
    price E P + price D Q ≤ log (D ⊻ E).card := by
  obtain ⟨G, H, hh, hg, hu, he, -⟩ := h.split hx
  have hs := hh.separated hn
  rw [sups_comm E D, sups_comm E G, sups_comm E H] at hs
  have ha : (0 : ℝ) < (G ⊻ E).card := Nat.cast_pos.mpr <|
    card_pos.mpr <| sups_nonempty.mpr ⟨hg.full.nonempty, k.full.nonempty⟩
  have hb : (0 : ℝ) < (H ⊻ E).card := Nat.cast_pos.mpr <|
    card_pos.mpr <| sups_nonempty.mpr ⟨hu.full.nonempty, k.full.nonempty⟩
  have hl := split_log (p := 1) (q := 1) (by norm_num) (by norm_num)
    ha.le hb.le (fun _ => ha) (fun _ => hb)
  norm_num [splitCost] at hl
  rw [absent_price k.full.nonempty hx hn, hs, Nat.cast_add]
  linarith only [hl, price_split hh.toPieces he Q, ih G hg, ih H hu]

theorem boolean_product {D E : Finset (Finset α)} {P Q : Finset α}
    (h : BooleanTrace D P) (k : BooleanTrace E Q) :
    price E P + price D Q ≤ log (D ⊻ E).card := by
  by_cases hp : P ⊆ ground E
  · by_cases hq : Q ⊆ ground D
    · have ha := shared_price h k hp
      have hb := shared_price k h hq
      rw [sups_comm E D] at hb
      linarith
    · obtain ⟨x, hx, hn⟩ := not_subset.mp hq
      rw [add_comm, sups_comm]
      apply split_price k h hx hn
      intro G hg
      rw [add_comm, sups_comm]
      exact boolean_product h hg
  · obtain ⟨x, hx, hn⟩ := not_subset.mp hp
    exact split_price h k hx hn (fun G hg => boolean_product hg k)
termination_by P.card + Q.card
decreasing_by
  all_goals have := card_erase_lt_of_mem hx; omega

end Frankl
