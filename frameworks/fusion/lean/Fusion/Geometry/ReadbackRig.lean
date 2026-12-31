module

public import Fusion.Geometry.FoldRig

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open Probe

namespace Optic

variable (O : Optic)

def commands (r : ℝ) := Icc (O.lo+r) (O.hi-r)

def recentered (r J h : ℝ) :=
  ∀ j ∈ Mount.settings J r, ∃ t : ℝ, ∀ c, O.matched j c → feed c O.k t h

def constantCenter (r J h : ℝ) :=
  ∃ t : ℝ, ∀ j ∈ Mount.settings J r, ∀ c, O.matched j c → feed c O.k t h

def minimizers (A : Mount) (r : ℝ) : Set ℝ :=
  if r < O.L then {A.secant-r}
  else if r = O.L then Icc (O.lo+r) (A.secant-r)
  else {O.lo+r}

def rangeLaw (A : Mount) (r : ℝ) :=
  (O.commands r).Nonempty ∧
  (∀ J ∈ O.commands r, Mount.settings J r ⊆ Icc O.lo O.hi ∧
    ∀ h : ℝ, (O.recentered r J h ↔ A.readWidth r J ≤ 2*h) ∧
      (O.constantCenter r J h ↔ A.fixedWidth r J ≤ 2*h)) ∧
  (∃ J ∈ O.commands r, A.balance r J ∧ IsMinOn (A.readWidth r) (O.commands r) J) ∧
  (∀ J : ℝ, IsMinOn (A.fixedWidth r) (O.commands r) J ∧ J ∈ O.commands r ↔
    J ∈ O.minimizers A r)

def priceGap (A : Mount) :=
  O.lo+O.L < A.secant-O.L ∧
  (∀ J, A.balance O.L J → J ∈ O.commands O.L ∧
    O.recentered O.L J (33*O.W^2/16)) ∧
  ∀ J ∈ O.commands O.L, (∀ h, O.constantCenter O.L J h → 31*O.H.R*O.W/128 ≤ h) ∧
    ¬ O.constantCenter O.L J (33*O.W^2/16)

end Optic

def ReadbackRigTarget : Prop :=
  ∀ (O : Optic) (j : ℝ) (c : Cell) (A : Mount),
    j ∈ Icc O.lo O.hi → O.matched j c → O.mounted c A →
      A.W = O.W ∧ A.L = O.L ∧ A.secant ∈ Icc (7*O.H.R/16) (15*O.H.R/32) ∧
      (∀ r ∈ Icc 0 (O.H.R/64), O.rangeLaw A r) ∧ O.priceGap A

end Fusion.Geometry
