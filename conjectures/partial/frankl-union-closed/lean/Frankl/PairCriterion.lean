module

public import Frankl.LocalDefect
public import Frankl.Copies

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

variable {S T P Q : Finset α} {D E H : Finset (Finset α)}

variable {ι : Type u} [Fintype ι] {C : ι → Finset (Finset α)}

noncomputable def frequency (F : Finset (Finset α)) (x : α) : ℝ :=
  (degree F x : ℝ) / F.card

noncomputable def logTotal (C : ι → Finset (Finset α)) : ℝ :=
  ∑ i, log (C i).card

noncomputable def pairTotal (C : ι → Finset (Finset α)) : ℝ :=
  ∑ i, ∑ j, log (C i ⊻ C j).card

def PairCriterion : Prop :=
  ∀ (β κ : Type u) [DecidableEq β] [Fintype κ] (A : κ → Finset (Finset β)),
    (∀ i, (A i).Nonempty) → (∀ i, SupClosed (↑(A i) : Set (Finset β))) →
    (∀ x, 2 * ∑ i, frequency (A i) x ≤ Fintype.card κ) →
    Fintype.card κ * logTotal A ≤ pairTotal A

structure PairWitness (C : ι → Finset (Finset α)) : Prop where
  inhabited : ∀ i, (C i).Nonempty
  closed : ∀ i, SupClosed (↑(C i) : Set (Finset α))
  small : ∀ x, 2 * ∑ i, frequency (C i) x ≤ Fintype.card ι
  gap : pairTotal C < Fintype.card ι * logTotal C

end Frankl
