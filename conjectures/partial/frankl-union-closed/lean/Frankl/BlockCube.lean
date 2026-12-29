module

public import Frankl.LowerAverage
public import Frankl.Balanced

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

variable {T D E : Finset (Finset α)} {C : Finset α}

structure Blocks (T : Finset (Finset α)) : Prop where
  inhabited : ∀ C ∈ T, C.Nonempty
  separate : Set.PairwiseDisjoint (↑T : Set (Finset α)) id

def BlockCube (F : Finset (Finset α)) : Prop :=
  ∅ ∈ F ∧ HalfOn F (ground F) ∧
  ∃ T ⊆ F, Blocks T ∧ ground T = ground F ∧ F.card = 2 ^ T.card

structure Tight (F : Finset (Finset α)) : Prop where
  nonempty : F.Nonempty
  closed : SupClosed (↑F : Set (Finset α))
  small : ∀ x, 2 * degree F x ≤ F.card

structure MinimalTight (F : Finset (Finset α)) : Prop extends Tight F where
  defect : ¬ BlockCube F
  smaller : ∀ G : Finset (Finset α), G.card < F.card → Tight G → BlockCube G

def partialBlocks (T : Finset (Finset α)) (A : Finset α) :=
  T.filter fun C => ¬ C ⊆ A

def missingParts (T : Finset (Finset α)) (A : Finset α) :=
  (partialBlocks T A).image fun C => C \ A

end Frankl
