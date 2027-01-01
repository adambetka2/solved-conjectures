module

public import Frankl.TwoPositions

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

namespace Window

abbrev Z := Fin 98
abbrev P := Z ⊕ Fin 4
abbrev T := P ⊕ Fin 2
abbrev Point := T ⊕ Z

def extra (j : Z) : P := .inr ⟨min 3 (j.val / 2), by omega⟩

def pos (j : Z) : Finset P :=
  {.inl j, .inl (j+1), .inl (j+2)} ∪ if j.val < 53 then {extra j} else ∅

def neg (j : Z) : Finset P :=
  {.inl (j+3)} ∪ if j.val < 53 then ∅ else {extra j}

def upper (j : Z) := univ \ neg j

def weight (i : P) (j : Z) : ℕ := if i ∈ pos j then 2 else if i ∈ neg j then 0 else 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem masks : ∀ j, pos j ⊆ upper j ∧ (upper j).card - (pos j).card = 97 ∧
    upper j ≠ univ := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem weights : ∀ i, ∑ j, weight i j = 100 := by
  decide +kernel

end Window

end Frankl
