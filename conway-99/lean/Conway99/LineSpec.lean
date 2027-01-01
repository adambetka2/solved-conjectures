module

public import Conway99.GramSound

@[expose] public section
set_option autoImplicit false

namespace Conway99

namespace LineGram

open GramSearch

def bitL (t i : ℕ) : ℤ := ((t / 2 ^ (i + 1) % 2 : ℕ) : ℤ)

def uL (t i : ℕ) : ℤ := 1 - 3 * bitL t i

def sL (t : ℕ) : ℤ := uL t 0 + uL t 1 + uL t 2

def dL (t : ℕ) : ℤ := bitL t 0 - bitL t 1

def cL (t t' : ℕ) : ℤ :=
  -6 * (uL t 0 * uL t' 0 + uL t 1 * uL t' 1 + uL t 2 * uL t' 2) + sL t * sL t'

def offL (t t' : ℕ) : ℤ := 2 * (18 + cL t t') + 63 * (dL t * dL t')

def patCount (τ Q : ℕ) : ℕ :=
  if Q = 0 then 4 - τ else if Q = 1 ∨ Q = 2 ∨ Q = 4 ∨ Q = 7 then τ else 2 - τ

def cntL (τ P t : ℕ) : ℕ :=
  if t % 2 = 1 then (if t / 2 = P then 1 else 0)
  else patCount τ (t / 2) - (if t / 2 = P then 1 else 0)

def rowsL (τ P : ℕ) : List ℕ :=
  (List.range 16).flatMap fun t => List.replicate (cntL τ P t) t

def specL (τ P : ℕ) : Spec where
  n := 10
  typ := fun i => (rowsL τ P).getD i 0
  nrm := fun t => offL t t + 108 - 72 * ((t % 2 : ℕ) : ℤ)
  val := fun t t' => (List.range 6).map fun r : ℕ => offL t t' - 36 * (r : ℤ)
  cls := fun _ => 0
  m := 252
  lastC := 99
  wt := fun t t' v => if t' < t then 8 ^ ((offL t t' - v) / 36).toNat else 0

end LineGram

end Conway99
