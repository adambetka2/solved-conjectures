module

public import Frankl.TripleTags

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

namespace TripleTags


theorem label_degree (b : Bool) (x : ℕ) :
    degree (family b) (.inl x) =
    ((range 8).filter fun i => x ∈ Twin.label 8 b i).card * 4096 := by
  rw [degree, family, filter_image, card_image_of_injOn ((inj b).mono
    (coe_subset.mpr (filter_subset _ _)))]
  simp only [pack, inl_mem_disjSum, domain]
  rw [filter_product_left (fun i => x ∈ Twin.label 8 b i), card_product, card_powerset,
    card_univ]
  rfl

theorem bit_degree (b : Bool) (x : I) :
    degree (family b) (.inr (.inl x)) = 16384 := by
  rw [degree, family, filter_image, card_image_of_injOn ((inj b).mono
    (coe_subset.mpr (filter_subset _ _)))]
  simp only [pack, inr_mem_disjSum, inl_mem_disjSum, domain]
  rw [filter_product_right (fun A => x ∈ A), card_product, card_range, ← degree,
    Window.all_degree]
  rfl

theorem first_mark {R : Finset I} (hr : R ∈ triples) :
    degree (family true) (.inr (.inr R)) = 4096 := by
  rw [degree, family, filter_image, card_image_of_injOn ((inj true).mono
    (coe_subset.mpr (filter_subset _ _)))]
  have he (p : ℕ × Finset I) : Sum.inr (Sum.inr R) ∈ pack true p ↔ p.1 = 0 := by
    by_cases h : p.1 = 0 <;> simp [pack,mark,h,hr]
  simp only [he, domain]
  rw [filter_product_left (fun i : ℕ => i = 0), card_product, card_powerset, card_univ]
  decide

theorem second_mark {R : Finset I} (hr : R ∈ triples) :
    degree (family false) (.inr (.inr R)) = 28672 := by
  let V := (univ : Finset I)
  have he : V.powerset.filter (fun A => Disjoint R A) = (V \ R).powerset := by
    ext A
    simp only [mem_filter, mem_powerset, subset_sdiff, disjoint_comm (a := A)]
  have hh := card_filter_add_card_filter_not (s := V.powerset) (fun A => Disjoint R A)
  rw [he, card_powerset, card_powerset, card_sdiff_of_subset (subset_univ _),
    (mem_powersetCard.mp hr).2] at hh
  have hc : V.card = 12 := by rw [show V = univ from rfl, card_univ]; rfl
  rw [hc] at hh
  rw [degree, family, filter_image, card_image_of_injOn ((inj false).mono
    (coe_subset.mpr (filter_subset _ _)))]
  simp only [pack, inr_mem_disjSum, mark, Bool.false_eq_true, ite_false, hit, mem_filter,
    hr, true_and, domain]
  rw [filter_product_right (fun A => ¬ Disjoint R A), card_product, card_range]
  change 8 * (V.powerset.filter (fun A => ¬ Disjoint R A)).card = 28672
  omega

attribute [local irreducible] family

theorem support (b : Bool) {x : Point} (hx : x ∈ ground (family b)) :
    x ∈ (range 8).disjSum ((univ : Finset I).disjSum triples) := by
  obtain ⟨A, ha, hx⟩ := mem_ground.mp hx
  unfold family at ha
  obtain ⟨p, -, rfl⟩ := mem_image.mp ha
  rcases x with x | x | R
  · exact inl_mem_disjSum.mpr (mem_filter.mp (inl_mem_disjSum.mp hx)).1
  · simp
  · have hm : R ∈ mark b p.1 p.2 := inr_mem_disjSum.mp (inr_mem_disjSum.mp hx)
    simp only [inr_mem_disjSum]
    unfold mark at hm
    split at hm
    · split at hm
      · exact hm
      · exact False.elim (notMem_empty _ hm)
    · exact (mem_filter.mp hm).1

theorem balanced : EqualPair (family true) (family false) := by
  refine ⟨card_pos.mp (by rw [size]; decide), card_pos.mp (by rw [size]; decide),
    closed true, closed false, by rw [size, size], ?_⟩
  intro x hx
  have hs := (mem_union.mp hx).elim (fun h => support true h) (fun h => support false h)
  rw [size]
  rcases x with x | x | R
  · rw [label_degree, label_degree, ← Nat.add_mul,
      Twin.label_count (mem_range.mp (inl_mem_disjSum.mp hs))]
  · rw [bit_degree, bit_degree]
  · have hr := inr_mem_disjSum.mp (inr_mem_disjSum.mp hs)
    rw [first_mark hr, second_mark hr]

end TripleTags

end Frankl
