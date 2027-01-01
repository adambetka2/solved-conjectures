module

public import Frankl.BitExchange
public import Frankl.TagExample

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

namespace TagExample

def switch (A : Finset (Fin 5)) : Finset (Fin 5) :=
  if 2 ∈ A then
    (if 0 ∈ A then {3} else ∅) ∪ (if 1 ∈ A then {4} else ∅)
  else
    {2,3,4} ∪ (if 3 ∈ A then {0} else ∅) ∪ (if 4 ∈ A then {1} else ∅)

def high (A : Finset (Fin 5)) := decide (2 ∈ A)

def carry (A : Finset (Fin 5)) := decide (0 ∈ A)

def write (A : Finset (Fin 5)) (b : Bool) :=
  A ∪ (if high A then (if 1 ∈ A then {1} else {0}) else if b then {0} else {1})

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem exchange : Exchange.Rule left right switch high carry write := by
  constructor
  · unfold Exchange.Flip
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem shared (n : ℕ) : Exchange.Code left right switch n := exchange.code n

end TagExample

end Frankl
