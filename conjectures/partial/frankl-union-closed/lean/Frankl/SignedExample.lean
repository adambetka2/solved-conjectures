module

public import Frankl.SignedProduct

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

namespace SignedExample


set_option synthInstance.maxSize 1024

attribute [local irreducible] Window.left Window.right Window.inputs Window.wide Window.narrow
  TripleTags.family TripleTags.subsetRows TripleTags.broad TripleTags.scarce

def left := tensor Window.left (copies (TripleTags.family true) 8)

def right := tensor Window.right (copies (TripleTags.family false) 8)

theorem exclude {α : Type} [DecidableEq α] {F G U V : Finset (Finset α)}
    (hp : EqualPair F G) (hu : U ⊆ F) (hl : Limits F G U V)
    (hg : V.card * 2 < U.card) :
    (EqualPair F G ∧ ¬ SignedCover F G 2) ∧
    ∀ k : ℕ, ∃ n : ℕ, EqualPair (copies F (n+1)) (copies G (n+1)) ∧
      ¬ SignedCover (copies F (n+1)) (copies G (n+1)) k :=
  ⟨⟨hp, fun h => hg.not_ge (hl.capacity hu h)⟩, hl.obstruction hu (by omega) hp⟩

theorem balanced : EqualPair left right :=
  Window.balanced.product (TripleTags.balanced.power 7)

theorem sub : (tensor Window.inputs (copies TripleTags.subsetRows 8)) ⊆ left :=
  tensor_mono Window.within (copies_subset TripleTags.sub 8)

theorem limited : Limits left right (tensor Window.inputs (copies TripleTags.subsetRows 8))
    (tensor Window.narrow (copies TripleTags.broad 8) ∪
      tensor Window.wide (copies TripleTags.scarce 8)) := by
  exact limit_blocks Window.balanced.left (Window.total Window.left) TripleTags.total
    (Exchange.cover_up Window.inputs_up Window.thin)
    (fun _ ha _ hx => TripleTags.restricted ha hx) 8

theorem product_exclude {α β : Type} [DecidableEq α] [DecidableEq β]
    {U V C : Finset (Finset α)} {S R W : Finset (Finset β)}
    {F G : Finset (Finset (α ⊕ Fin 8 × β))}
    (hp : EqualPair F G) (ht : tensor U (copies S 8) ⊆ F)
    (hl : Limits F G (tensor U (copies S 8))
      (tensor V (copies R 8) ∪ tensor C (copies W 8)))
    (hu : U.card = 2^98) (hs : S.card = 28672) (hv : V.card ≤ 99)
    (hc : C.card ≤ 2^104 * 99) (hr : R.card ≤ 4096 + 56 * 531441)
    (hw : W.card ≤ 4096 + 56 * 79) :
    (EqualPair F G ∧ ¬ SignedCover F G 2) ∧
    ∀ k : ℕ, ∃ n : ℕ, EqualPair (copies F (n+1)) (copies G (n+1)) ∧
      ¬ SignedCover (copies F (n+1)) (copies G (n+1)) k := by
  apply exclude hp ht hl
  refine lt_of_le_of_lt (Nat.mul_le_mul_right 2 (card_union_le _ _)) ?_
  rw [tensor_card, tensor_card, tensor_card, copies_card, copies_card, copies_card, hu, hs]
  refine lt_of_le_of_lt (Nat.mul_le_mul_right 2 (Nat.add_le_add
    (Nat.mul_le_mul hv (Nat.pow_le_pow_left hr _))
    (Nat.mul_le_mul hc (Nat.pow_le_pow_left hw _)))) ?_
  norm_num

theorem empty_row : (∅ : Finset TripleTags.Point) ∈ TripleTags.family false := by
  unfold TripleTags.family
  refine mem_image.mpr ⟨(7,∅),mem_product.mpr ⟨mem_range.mpr (by decide),
    mem_powerset.mpr (empty_subset _)⟩, ?_⟩
  have he : Twin.label 8 false 7 = ∅ := by decide
  simp [TripleTags.pack, TripleTags.mark, TripleTags.hit, he]

theorem empty_power {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    (he : ∅ ∈ F) (n : ℕ) : ∅ ∈ copies F n := by
  refine mem_image.mpr ⟨fun _ => ∅,Fintype.mem_piFinset.mpr fun _ => he,?_⟩
  ext ⟨i,x⟩
  simp

theorem size_product {α β : Type} [DecidableEq α] [DecidableEq β]
    {F G : Finset (Finset α)} {H K : Finset (Finset β)}
    (ht : F.card ≤ (F ⊻ G).card) (he : ∅ ∈ K) :
    (tensor F H).card ≤ (tensor F H ⊻ tensor G K).card := by
  rw [Phase.tensor_sups,tensor_card,tensor_card]
  exact Nat.mul_le_mul ht (card_le_card fun X hx => mem_sups.mpr ⟨X,hx,∅,he,union_empty _⟩)

theorem unrestricted : left.card ≤ (left ⊻ right).card :=
  size_product (H := copies (TripleTags.family true) 8) Window.unrestricted (empty_power empty_row 8)

attribute [local irreducible] left right

theorem one_bit : EqualPair left right ∧ ¬ SignedCover left right 2 :=
  (product_exclude balanced sub limited Window.inputs_card TripleTags.subset_size
    Window.tight_count Window.wide_count TripleTags.broad_size TripleTags.scarce_size).1

theorem finite_labels (k : ℕ) :
    ∃ n : ℕ, EqualPair (copies left (n+1)) (copies right (n+1)) ∧
      ¬ SignedCover (copies left (n+1)) (copies right (n+1)) k :=
  (product_exclude balanced sub limited Window.inputs_card TripleTags.subset_size
    Window.tight_count Window.wide_count TripleTags.broad_size TripleTags.scarce_size).2 k

end SignedExample

end Frankl
