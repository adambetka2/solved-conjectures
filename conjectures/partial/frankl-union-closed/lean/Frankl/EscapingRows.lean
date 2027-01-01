module

public import Frankl.WindowObstruction

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G C D U V : Finset (Finset α)} {k n : ℕ}

namespace Exchange

def Escape (F G U : Finset (Finset α)) : Prop :=
  ∀ (L R : Finset (Finset α)), L ⊆ F → R ⊆ F → L.card = U.card → R.card = U.card →
    ∀ e : Finset α × Finset α → Bool × (Finset α × Finset α),
      Set.InjOn e ↑(F ×ˢ F) →
      (∀ a ∈ F ×ˢ F, (e a).2.1 ∈ F ⊻ G ∧ (e a).2.2 ∈ F ⊻ G) →
      ∃ a ∈ L ×ˢ R, ∀ A ∈ U, ¬ A ⊆ (e a).2.1 ∧ ¬ A ⊆ (e a).2.2

theorem escape (hv : ∀ A ∈ U, ∀ X ∈ F ⊻ G, A ⊆ X → X ∈ V)
    (hc : F ⊻ G ⊆ C) (hgap : 4 * V.card * C.card < U.card ^ 2) : Escape F G U := by
  intro L R hl hr el er e hi he
  have hs : L ×ˢ R ⊆ F ×ˢ F := product_subset_product hl hr
  by_contra! h
  let W := (univ : Finset Bool) ×ˢ ((V ×ˢ C) ∪ (C ×ˢ V))
  have hm : Set.MapsTo e ↑(L ×ˢ R) ↑W := by
    intro a ha
    obtain ⟨A, hA, hf⟩ := h a ha
    obtain ⟨h1,h2⟩ := he a (hs ha)
    refine mem_product.mpr ⟨mem_univ _, mem_union.mpr ?_⟩
    by_cases h' : A ⊆ (e a).2.1
    · exact .inl (mem_product.mpr ⟨hv _ hA _ h1 h', hc h2⟩)
    · exact .inr (mem_product.mpr ⟨hc h1, hv _ hA _ h2 (hf h')⟩)
  have he' := card_le_card_of_injOn e hm (hi.mono (coe_subset.mpr hs))
  rw [card_product, el, er, ← sq, show W = _ from rfl, card_product, card_univ,
    Fintype.card_bool] at he'
  have ht := he'.trans (Nat.mul_le_mul_left _ (card_union_le _ _))
  rw [card_product, card_product] at ht
  exact hgap.not_ge (ht.trans (le_of_eq (by ring)))

end Exchange

end Frankl
