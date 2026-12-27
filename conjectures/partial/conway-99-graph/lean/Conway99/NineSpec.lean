module

public import Conway99.GramSound

@[expose] public section
set_option autoImplicit false

namespace Conway99

namespace NineGram

open GramSearch

def typ9 (i : ℕ) : ℕ := if i < 3 then 0 else 1

def spec9 : Spec where
  n := 11
  typ := typ9
  nrm := fun τ => if τ = 0 then 4 else 2
  val := fun _ _ => (List.range 6).map fun r => 1 - (r : ℤ)
  cls := fun _ => 0
  m := 7
  lastC := 99
  wt := fun τ τ' v => if τ' < τ then 8 ^ (1 - v).toNat else 0

end NineGram

end Conway99
