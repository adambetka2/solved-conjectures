module

public import Frankl.LocalDefect

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

variable {S T P Q : Finset α} {D E H : Finset (Finset α)}

structure BooleanTrace (D : Finset (Finset α)) (P : Finset α) : Prop where
  closed : SupClosed (↑D : Set (Finset α))
  full : D.Shatters P
  card : D.card = 2 ^ P.card

theorem shatter_size (h : D.Shatters P) : 2 ^ P.card ≤ D.card := by
  rw [← card_powerset, ← shatters_iff.mp h]
  exact card_image_le

namespace BooleanTrace

theorem inj (h : BooleanTrace D P) : Set.InjOn (fun A => P ∩ A) ↑D := by
  apply card_image_iff.mp
  rw [shatters_iff.mp h.full, card_powerset, h.card]

theorem determine (h : BooleanTrace D P) (ha : A ∈ D) (hb : B ∈ D)
    (hs : P ∩ A ⊆ P ∩ B) : A ⊆ B := by
  have he : A ∪ B = B := h.inj (h.closed ha hb) hb (by
    dsimp only
    rw [inter_union_distrib_left, union_eq_right.mpr hs])
  exact union_eq_right.mp he

theorem least (h : BooleanTrace D P) : ∃ A ∈ D, ∀ B ∈ D, A ⊆ B := by
  obtain ⟨A, ha, he⟩ := h.full (empty_subset _)
  exact ⟨A, ha, fun B hb => h.determine ha hb (by rw [he]; exact empty_subset _)⟩

theorem split (h : BooleanTrace D P) (hx : x ∈ P) :
    ∃ G H, Mixture.Slice D G H x ∧ BooleanTrace G (P.erase x) ∧
      BooleanTrace H (P.erase x) ∧ G.card = H.card ∧ H.card = degree D x := by
  obtain ⟨A, ha, he⟩ := h.full (empty_subset _)
  have hn : x ∉ A := by
    intro ht
    have hu := mem_inter.mpr ⟨hx, ht⟩
    rw [he] at hu
    exact notMem_empty _ hu
  obtain ⟨B, hb, hs⟩ := h.full.exists_superset
  have hd : degree D x < D.card := by
    refine lt_of_le_of_ne (card_filter_le _ _) ?_
    intro hc
    exact hn (card_filter_eq_iff.mp hc _ ha)
  obtain ⟨G, H, hh, hm⟩ := Mixture.slice_exists h.closed (mem_subset_ground hb (hs hx)) hd
  have h₀ : G.Shatters (P.erase x) := by
    intro T ht
    obtain ⟨L, hl, hf⟩ := h.full (ht.trans (erase_subset _ _))
    have ht' : x ∉ T := fun ht' => notMem_erase _ _ (ht ht')
    have hl' : x ∉ L := by
      intro hi
      exact ht' (hf ▸ mem_inter.mpr ⟨hx, hi⟩)
    rw [← hh.cover, mem_union] at hl
    exact ⟨L, hl.resolve_right (fun he => hl' (hh.upper L he)),
      by rw [erase_inter, hf, erase_eq_of_notMem ht']⟩
  have h₁ : H.Shatters (P.erase x) := by
    intro T ht
    obtain ⟨L, hl, hf⟩ := h.full (insert_subset hx (ht.trans (erase_subset _ _)))
    have ht' : x ∉ T := fun ht' => notMem_erase _ _ (ht ht')
    have hl' : x ∈ L := (mem_inter.mp (hf.symm ▸ mem_insert_self x T)).2
    rw [← hh.cover, mem_union] at hl
    exact ⟨L, hl.resolve_left (fun hl => hh.lower (mem_subset_ground hl hl')),
      by rw [erase_inter, hf, erase_insert ht']⟩
  have ha := shatter_size h₀
  have hb := shatter_size h₁
  have ht := hh.add
  rw [h.card, ← card_erase_add_one hx, pow_succ] at ht
  exact ⟨G, H, hh, ⟨(Mixture.mem_blocks.mp hh.left).2.2, h₀, by omega⟩,
    ⟨(Mixture.mem_blocks.mp hh.right).2.2, h₁, by omega⟩, by omega, hm⟩

theorem fair (h : BooleanTrace D P) (hx : x ∈ P) : 2 * degree D x = D.card := by
  obtain ⟨G, H, hu, -, -, he, hf⟩ := h.split hx
  have := hu.add
  omega

theorem abundant (h : BooleanTrace D P) (hx : x ∈ ground D) : D.card ≤ 2 * degree D x := by
  let G := D.filter fun L => x ∉ L
  by_cases hn : G.Nonempty
  · obtain ⟨A, ha, hm⟩ := exists_max_image G Finset.card hn
    obtain ⟨ha', hxa⟩ := mem_filter.mp ha
    have hs : ¬ P ⊆ A := by
      intro hp
      obtain ⟨B, hb, hxb⟩ := mem_ground.mp hx
      exact hxa (h.determine hb ha' (by rw [inter_eq_left.mpr hp]; exact inter_subset_left) hxb)
    obtain ⟨y, hy, hny⟩ := not_subset.mp hs
    have hc : degree D y ≤ degree D x := by
      apply card_le_card
      intro B hb
      obtain ⟨hb, hyb⟩ := mem_filter.mp hb
      refine mem_filter.mpr ⟨hb, ?_⟩
      by_contra ht
      have hh : A ∪ B ∈ G :=
        mem_filter.mpr ⟨h.closed ha' hb, fun h => (mem_union.mp h).elim hxa ht⟩
      exact (card_lt_card (show A ⊂ A ∪ B from ⟨subset_union_left, fun hl =>
        hny (hl (mem_union_right A hyb))⟩)).not_ge (hm _ hh)
    exact (h.fair hy).symm.le.trans (Nat.mul_le_mul_left _ hc)
  · have he : degree D x = D.card :=
      card_filter_eq_iff.mpr fun A ha => by
        by_contra he
        exact hn ⟨A, mem_filter.mpr ⟨ha, he⟩⟩
    omega

end BooleanTrace

end Frankl
