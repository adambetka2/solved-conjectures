module

public import Mathlib.Order.SupClosed
public import Mathlib.Data.Finset.Card

@[expose] public section

open scoped Classical

namespace Frankl

universe u

def Conjecture : Prop :=
  ∀ (α : Type u) (F : Finset (Set α)),
    SupClosed (↑F : Set (Set α)) →
    (∃ A ∈ F, A.Nonempty) →
    ∃ x : α, F.card ≤ 2 * (F.filter fun A => x ∈ A).card

end Frankl
