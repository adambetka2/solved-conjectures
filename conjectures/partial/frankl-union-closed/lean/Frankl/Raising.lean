module

public import Frankl.Sections

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {U J S : Finset (Finset α)}

structure Layer (F U : Finset (Finset α)) : Prop where
  sub : U ⊆ F
  upper : ∀ ⦃A B⦄, A ∈ U → B ∈ F → A ⊆ B → B ∈ U

structure Raised (F U J : Finset (Finset α)) : Prop extends Layer F J where
  size : J.card = U.card
  cuts : ∀ S, Layer F S → (J \ S).card ≤ (U \ S).card

omit [DecidableEq α] in
theorem layer_self (F : Finset (Finset α)) : Layer F F :=
  ⟨Subset.rfl, fun _ _ _ hb _ => hb⟩

theorem raise_layer (hu : U ⊆ F) : ∃ J, Raised F U J := by
  classical
  let L := F.powerset.filter fun J => J.card = U.card ∧
    ∀ S, Layer F S → (J \ S).card ≤ (U \ S).card
  have he : U ∈ L := mem_filter.mpr ⟨mem_powerset.mpr hu, rfl, fun _ _ => le_rfl⟩
  obtain ⟨J, hj, hm⟩ := L.exists_max_image (fun J => ∑ A ∈ J, A.card) ⟨U, he⟩
  obtain ⟨hjf, hs, hc⟩ := mem_filter.mp hj
  have hsub := mem_powerset.mp hjf
  refine ⟨J, ⟨⟨hsub, ?_⟩, hs, hc⟩⟩
  intro A B ha hb hab
  by_contra hn
  have hb' : B ∉ J.erase A := fun h => hn (mem_of_mem_erase h)
  have hc' : insert B (J.erase A) ∈ L := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hb ((erase_subset _ _).trans hsub)), ?_, ?_⟩
    · rw [card_insert_of_notMem hb', card_erase_add_one ha, hs]
    · intro S hS
      apply le_trans _ (hc S hS)
      by_cases h : B ∈ S
      · rw [insert_sdiff_of_mem _ h, erase_sdiff_comm]
        exact card_erase_le
      · have ha' : A ∈ J \ S := mem_sdiff.mpr ⟨ha, fun haS => h (hS.upper haS hb hab)⟩
        rw [insert_sdiff_of_notMem _ h, erase_sdiff_comm, card_insert_of_notMem,
          card_erase_add_one ha']
        exact fun hh => hn (mem_sdiff.mp (mem_of_mem_erase hh)).1
  have hle := hm _ hc'
  rw [sum_insert hb'] at hle
  have hlt : A.card < B.card :=
    card_lt_card ⟨hab, fun h => hn ((Subset.antisymm hab h) ▸ ha)⟩
  have ht := sum_erase_add J (fun C => C.card) ha
  omega

theorem Layer.projected (hc : SupClosed (↑F : Set (Finset α))) (hu : Layer F U) (x : α) :
    Layer (project F x) (project U x) := by
  refine ⟨image_mono (fun A : Finset α => A.erase x) hu.sub, ?_⟩
  intro A B ha hb hab
  obtain ⟨A, hA, rfl⟩ := mem_image.mp ha
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨A ∪ B, hu.upper hA (hc (hu.sub hA) hB) subset_union_left,
    (erase_union_distrib _ _ _).trans (union_eq_right.mpr hab)⟩

theorem Layer.pairs_sub (hu : Layer F U) (x : α) :
    pairs U x ⊆ project F x :=
  (inter_subset_left.trans (member_project _ _)).trans (image_mono (fun A : Finset α => A.erase x) hu.sub)

theorem Raised.degree_cut (hj : Raised F U J) (hs : Layer F S) (y : α) :
    degree J y ≤ degree S y + (U \ S).card := by
  have hle : J.filter (fun A => y ∈ A) ⊆ S.filter (fun A => y ∈ A) ∪ (J \ S) := by
    intro A ha
    obtain ⟨ha, hya⟩ := mem_filter.mp ha
    by_cases h : A ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨h, hya⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ha, h⟩)
  exact (card_le_card hle).trans ((card_union_le _ _).trans (Nat.add_le_add_left (hj.cuts S hs) _))

end Frankl
