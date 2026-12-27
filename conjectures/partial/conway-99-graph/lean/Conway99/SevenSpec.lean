module

public import Conway99.GramSound

@[expose] public section
set_option autoImplicit false

namespace Conway99

namespace SevenGram

open GramSearch

def cOf (τ : ℕ) : ℤ := if τ % 3 = 0 then 1 else if τ % 3 = 1 then -1 else 0

def typ1 (i : ℕ) : ℕ := if i < 3 then 3 else if i < 6 then 4 else 5

def spec1 : Spec where
  n := 12
  typ := typ1
  nrm := fun τ => if τ = 5 then 8 else 6
  val := fun τ τ' => (List.range 5).map fun r => 3 * (r : ℤ) - 4 - 2 * cOf τ * cOf τ'
  cls := cOf
  m := 21
  lastC := 5
  wt := fun τ τ' v =>
    if τ' < τ then 8 ^ (5 * τ' + ((v + 4 + 2 * cOf τ * cOf τ') / 3).toNat) else 0

def typ2 (a b c i : ℕ) : ℕ :=
  if i < a then 0 else if i < a + b then 1 else if i < a + b + c then 2
  else if i < 3 + b + c then 3 else if i < 6 + c then 4 else 5

def lastC2 (a b c : ℕ) : ℕ :=
  if b < 3 then 5 + c else if a < 3 then 2 + b + c else a + b - 1

def nrm2 (τ : ℕ) : ℤ :=
  if τ = 0 ∨ τ = 1 then 5 else if τ = 2 then 7 else if τ = 5 then 15 else 13

def spec2 (a b c : ℕ) : Spec where
  n := 12
  typ := typ2 a b c
  nrm := nrm2
  val := fun τ τ' => (List.range 5).map fun r => 3 - 4 * (r : ℤ) - 2 * cOf τ * cOf τ'
  cls := cOf
  m := 28
  lastC := lastC2 a b c
  wt := fun τ τ' v =>
    if τ' < τ then 8 ^ (5 * τ' + ((3 - 2 * cOf τ * cOf τ' - v) / 4).toNat) else 0

end SevenGram

end Conway99
