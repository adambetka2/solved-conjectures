module

public import Frankl.PairTransfer
public import Frankl.CubeBound

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

variable {S T : Finset α} {D E H : Finset (Finset α)} {m n k i j : ℕ}

structure CrossPair (F G : Finset (Finset α)) : Prop where
  left : F.Nonempty
  right : G.Nonempty
  first : SupClosed (↑F : Set (Finset α))
  second : SupClosed (↑G : Set (Finset α))
  cap : ∀ x, G.card * degree F x + F.card * degree G x ≤ F.card * G.card

structure EqualPair (F G : Finset (Finset α)) : Prop where
  left : F.Nonempty
  right : G.Nonempty
  first : SupClosed (↑F : Set (Finset α))
  second : SupClosed (↑G : Set (Finset α))
  size : F.card = G.card
  equal : ∀ x ∈ ground F ∪ ground G, degree F x + degree G x = F.card

def CrossCriterion : Prop :=
  ∀ (β : Type u) [DecidableEq β] (D E : Finset (Finset β)), CrossPair D E →
    D.card * E.card ≤ (D ⊻ E).card ^ 2

def AbsorptionCriterion : Prop :=
  ∀ (β : Type u) [DecidableEq β] (D E : Finset (Finset β)), CrossPair D E →
    D ⊻ E ⊆ E → D.card ≤ E.card

def EqualCriterion : Prop :=
  ∀ (β : Type u) [DecidableEq β] (D E : Finset (Finset β)), EqualPair D E →
    D.card ≤ (D ⊻ E).card

end Frankl
