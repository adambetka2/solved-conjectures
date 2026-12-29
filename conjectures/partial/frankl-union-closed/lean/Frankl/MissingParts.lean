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

theorem Blocks.unique (h : Blocks T) (ha : A ∈ T) (hb : B ∈ T) (hx : x ∈ A) (hy : x ∈ B) :
    A = B := by
  by_contra hn
  exact disjoint_left.mp (show Disjoint A B from h.separate ha hb hn) hx hy

theorem Blocks.index (h : Blocks T) (ha : A ∈ T) (hb : B ∈ T) (hne : ¬ A ⊆ R)
    (he : A \ R = B \ R) : A = B := by
  obtain ⟨x, hx, hr⟩ := not_subset.mp hne
  have hh : x ∈ B \ R := he ▸ mem_sdiff.mpr ⟨hx, hr⟩
  exact h.unique ha hb hx (mem_sdiff.mp hh).1

theorem Blocks.parts_card (h : Blocks T) (A : Finset α) :
    (missingParts T A).card = (partialBlocks T A).card := by
  apply card_image_of_injOn
  intro L hl M hm he
  exact h.index (mem_filter.mp hl).1 (mem_filter.mp hm).1 (mem_filter.mp hl).2 he

theorem missing_ground (T : Finset (Finset α)) (A : Finset α) :
    ground (missingParts T A) = ground T \ A := by
  ext x
  constructor
  · intro hx
    obtain ⟨M, hm, hxm⟩ := mem_ground.mp hx
    obtain ⟨C, hc, rfl⟩ := mem_image.mp hm
    obtain ⟨hx, ha⟩ := mem_sdiff.mp hxm
    exact mem_sdiff.mpr ⟨mem_ground.mpr ⟨C, (mem_filter.mp hc).1, hx⟩, ha⟩
  · intro hx
    obtain ⟨hx, ha⟩ := mem_sdiff.mp hx
    obtain ⟨C, hc, hxc⟩ := mem_ground.mp hx
    have hh : C ∈ partialBlocks T A := mem_filter.mpr ⟨hc, fun he => ha (he hxc)⟩
    exact mem_ground.mpr ⟨C \ A, mem_image_of_mem (fun C => C \ A) hh, mem_sdiff.mpr ⟨hxc, ha⟩⟩

theorem missing_inj (he : A \ ground T = B \ ground T)
    (hm : missingParts T A = missingParts T B) : A = B := by
  have hf := congrArg ground hm
  rw [missing_ground, missing_ground] at hf
  ext x
  have hu := (congrArg (fun Y : Finset α => x ∈ Y) he).to_iff
  have hv := (congrArg (fun Y : Finset α => x ∈ Y) hf).to_iff
  simp only [mem_sdiff] at hu hv
  tauto

theorem Blocks.part_union (h : Blocks T) (hc : C ∈ T) (hl : L ∈ T) (hn : L ≠ C)
    (A : Finset α) : L \ (A ∪ C) = L \ A := by
  ext x
  rw [mem_sdiff, mem_sdiff, mem_union]
  have hx : x ∈ L → x ∉ C := fun hxl hxc => hn (h.unique hl hc hxl hxc)
  tauto

theorem Blocks.erase (h : Blocks T) (hc : C ∈ partialBlocks T A) :
    (missingParts T A).erase (C \ A) = missingParts T (A ∪ C) := by
  obtain ⟨hc, hn⟩ := mem_filter.mp hc
  ext M
  constructor
  · intro hm
    obtain ⟨hne, hm⟩ := mem_erase.mp hm
    obtain ⟨L, hl, rfl⟩ := mem_image.mp hm
    obtain ⟨hl, hh⟩ := mem_filter.mp hl
    have he := h.part_union hc hl (fun he => hne (he ▸ rfl)) A
    refine mem_image.mpr ⟨L, mem_filter.mpr ⟨hl, ?_⟩, he⟩
    intro ht
    exact hh (sdiff_eq_empty_iff_subset.mp (he ▸ sdiff_eq_empty_iff_subset.mpr ht))
  · intro hm
    obtain ⟨L, hl, rfl⟩ := mem_image.mp hm
    obtain ⟨hl, hh⟩ := mem_filter.mp hl
    have hne : L ≠ C := fun he => hh (he ▸ subset_union_right)
    have hna : ¬ L ⊆ A := fun he => hh (he.trans subset_union_left)
    rw [h.part_union hc hl hne A]
    exact mem_erase.mpr ⟨fun he => hne (h.index hl hc hna he),
      mem_image_of_mem (fun L => L \ A) (show L ∈ partialBlocks T A from mem_filter.mpr ⟨hl, hna⟩)⟩

end Frankl
