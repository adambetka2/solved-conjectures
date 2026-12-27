module

public import Conway99.GramSound

@[expose] public section
set_option autoImplicit false

namespace Conway99

namespace PlaneGram

open GramSearch

def typP (z p i : ℕ) : ℕ := if i < z then 0 else if i < z + p then 1 else 2

def specP (z p : ℕ) : Spec where
  n := 11
  typ := typP z p
  nrm := fun τ => if τ = 0 then 0 else if τ = 1 then 4 else 2
  val := fun _ _ => (List.range 6).map fun r => 1 - (r : ℤ)
  cls := fun _ => 0
  m := 7
  lastC := 99
  wt := fun τ τ' v => if τ' < τ then 8 ^ (1 - v).toNat else 0

end PlaneGram

end Conway99
