module

public import Frankl.SymmetricEscape

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

namespace TripleTags


abbrev I := Fin 12
abbrev Point := ℕ ⊕ I ⊕ Finset I

def triples := powersetCard 3 (univ : Finset I)

def hit (Y : Finset I) := triples.filter fun R => ¬ Disjoint R Y

def mark (b : Bool) (i : ℕ) (Y : Finset I) :=
  if b then (if i = 0 then triples else ∅) else hit Y

def pack (b : Bool) (p : ℕ × Finset I) : Finset Point :=
  (Twin.label 8 b p.1).disjSum (p.2.disjSum (mark b p.1 p.2))

def domain (J : Finset ℕ) := J ×ˢ (univ : Finset I).powerset

def family (b : Bool) := (domain (range 8)).image (pack b)

def low := (range 8).erase 0

def subsetRows := (domain low).image (pack true)

theorem inj (b : Bool) : Set.InjOn (pack b) ↑(domain (range 8)) := by
  rintro ⟨i,X⟩ hi ⟨j,Y⟩ hj he
  obtain ⟨hl, hm⟩ := disjSum_inj.mp he
  exact Prod.ext (Twin.label_inj b (mem_range.mp (mem_product.mp hi).1)
    (mem_range.mp (mem_product.mp hj).1) hl) (disjSum_inj.mp hm).1

theorem size (b : Bool) : (family b).card = 32768 := by
  rw [family, card_image_of_injOn (inj b), domain, card_product, card_powerset,
    card_univ, card_range]
  rfl

theorem sub : subsetRows ⊆ family true :=
  image_mono (pack true) (product_subset_product (erase_subset _ _) (Subset.refl _))

theorem low_size : low.card = 7 := by decide

theorem subset_size : subsetRows.card = 28672 := by
  have hh : domain low ⊆ domain (range 8) :=
    product_subset_product (erase_subset _ _) (Subset.refl _)
  rw [subsetRows, card_image_of_injOn ((inj true).mono (coe_subset.mpr hh)), domain,
    card_product, low_size, card_powerset, card_univ]
  rfl

theorem mark_union (b : Bool) (i j : ℕ) (X Y : Finset I) :
    mark b i X ∪ mark b j Y = mark b (min i j) (X ∪ Y) := by
  cases b
  · ext R
    simp [mark, hit]
    tauto
  · simp only [mark, ite_true]
    by_cases h : i = 0
    · subst i
      by_cases hj : j = 0 <;> simp [hj]
    · by_cases hj : j = 0
      · simp [hj, h]
      · have : min i j ≠ 0 := by omega
        simp [h, hj, this]

theorem closed (b : Bool) : SupClosed (↑(family b) : Set (Finset Point)) := by
  intro A ha B hb
  obtain ⟨⟨i,X⟩,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨⟨j,Y⟩,hj,rfl⟩ := mem_image.mp hb
  have ht : Twin.label 8 b i ∪ Twin.label 8 b j = Twin.label 8 b (min i j) := by
    rcases le_total i j with h|h
    · rw [min_eq_left h, union_eq_left.mpr (Twin.label_mono _ _ h)]
    · rw [min_eq_right h, union_eq_right.mpr (Twin.label_mono _ _ h)]
  refine mem_image.mpr ⟨(min i j, X ∪ Y), mem_product.mpr ⟨mem_range.mpr
    (lt_of_le_of_lt (min_le_left _ _) (mem_range.mp (mem_product.mp hi).1)),
    mem_powerset.mpr (subset_univ _)⟩, ?_⟩
  simp only [pack, disjSum_union, ht, mark_union]

end TripleTags

end Frankl
