module

public import Frankl.WholeLayer

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G C D U V : Finset (Finset α)} {k n : ℕ}


namespace Whole

variable {A : Finset α}

theorem Defect.nonempty (h : Defect F G U) : U.Nonempty := by
  have := h.gap
  rw [← card_pos]
  omega

theorem Defect.size (h : Defect F G U) (hf : SupClosed (↑F : Set (Finset α))) :
    U.card = (U ⊻ G).card + F.card / 2 + 1 := by
  obtain ⟨A,ha⟩ := h.nonempty
  have hh := h.minimal _ (erase_ssubset ha)
  have he : U.erase A ⊻ (F ⊻ G) ⊆ U ⊻ G :=
    (sups_subset_right (erase_subset _ _)).trans (layer_sups hf h.toLayer).subset
  have := card_le_card he
  have := card_erase_add_one ha
  have := h.gap
  omega

theorem Defect.lower (h : Defect F G U) (hf : SupClosed (↑F : Set (Finset α)))
    (P : Finset α → Prop) [DecidablePred P] (hl : ∀ ⦃X Y⦄, X ⊆ Y → P Y → P X)
    (hp : (U.filter P).Nonempty) :
    ((U ⊻ G).filter P).card < (U.filter P).card := by
  let S := U.filter fun A => ¬ P A
  have hs : S ⊂ U := by
    refine ⟨filter_subset _ _,fun h' => ?_⟩
    obtain ⟨A,ha⟩ := hp
    exact (mem_filter.mp (h' (mem_filter.mp ha).1)).2 (mem_filter.mp ha).2
  have ht : S ⊻ (F ⊻ G) ⊆ (U ⊻ G).filter fun X => ¬ P X := by
    intro X hx
    refine mem_filter.mpr ⟨(layer_sups hf h.toLayer).subset (sups_subset_right hs.1 hx),?_⟩
    obtain ⟨A,ha,B,_,rfl⟩ := mem_sups.mp hx
    exact fun hh => (mem_filter.mp ha).2 (hl subset_union_left hh)
  have hh := (h.minimal _ hs).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (card_le_card ht)) _)
  have hu : (U.filter P).card + S.card = U.card := card_filter_add_card_filter_not P
  have hv := card_filter_add_card_filter_not (s := U ⊻ G) P
  have := h.gap
  omega

theorem Defect.closed (h : Defect F G U) (hf : SupClosed (↑F : Set (Finset α))) :
    SupClosed (↑U : Set (Finset α)) :=
  fun _ ha _ hb => h.upper ha (hf (h.sub ha) (h.sub hb)) subset_union_left

theorem Defect.growth (h : Defect F G U) (hf : SupClosed (↑F : Set (Finset α)))
    (ha : A ∈ U) (hm : ∀ B ∈ U, B ⊆ A → A ⊆ B) : ForcesGrowth U G A := by
  intro R hr
  let S := U.filter fun X => X ⊆ A ∪ R
  have hh : A ∈ S := mem_filter.mpr ⟨ha,subset_union_left⟩
  have ht := h.lower hf (fun X => X ⊆ A ∪ R) (fun _ _ h1 h2 => h1.trans h2) ⟨A,hh⟩
  have he : A ∪ R ∈ (U ⊻ G).filter fun X => X ⊆ A ∪ R :=
    mem_filter.mpr ⟨sup_mem_sups ha hr,Subset.rfl⟩
  have hn : 1 < S.card := lt_of_le_of_lt (card_pos.mpr ⟨_,he⟩) ht
  have hc := card_erase_add_one hh
  obtain ⟨B,hb⟩ := card_pos.mp (show 0 < (S.erase A).card by omega)
  obtain ⟨hb',hb⟩ := mem_erase.mp hb
  obtain ⟨hb,hs⟩ := mem_filter.mp hb
  refine ⟨A ∪ B,h.closed hf ha hb,⟨subset_union_left,fun hx => ?_⟩,
    union_subset subset_union_left hs⟩
  have hc : B ⊆ A := subset_union_right.trans hx
  exact hb' (Subset.antisymm hc (hm _ hb hc))

end Whole

end Frankl
