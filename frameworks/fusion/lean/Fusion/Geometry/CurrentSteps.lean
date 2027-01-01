module

public import Fusion.Geometry.CoilLine

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set

variable {Y : Type}

namespace Diagnostic

variable (O : Diagnostic Y) (U t I J d : ℝ)

def clearance : ℝ := max 0 (max (I-U+|t|) (min I (J/2) - O.error))

def reverse (b x : ℝ) : ℝ := if 0 ≤ x then -b else b

def sampled (y : Y) : ℝ :=
  if min I (J/2) - O.error ≤ I-U+|t| then reverse I t
  else reverse (min I (J/2)) (O.estimate y + t)

def steps (I J : ℝ) (N : ℕ) (u : ℕ → ℝ) : Prop :=
  (∀ i ≤ N, |u i| ≤ I) ∧ (∀ i < N, |u (i+1)-u i| ≤ J)

def compatible (N : ℕ) (y : ℕ → Y) (x : ℕ → ℝ) : Prop :=
  steps U d N x ∧ ∀ i ≤ N, O.report (x i) (y i)

def shift (q : ℕ → ℝ) (z : ℝ) : ℕ → ℝ := fun i => q i + z

def ramp (N : ℕ) (y : ℕ → Y) (q : ℕ → ℝ) : Prop :=
  let L := min O.error U
  1 ≤ N ∧ q 0 = -U+L ∧ q N = U-L ∧ (∀ i < N, q i ≤ q (i+1)) ∧
  ∀ z, |z| ≤ L → O.compatible U d N y (shift q z)

def achieves : Prop :=
  ∀ N y, steps I J N (O.sampled U t I J ∘ y) ∧
    ∀ x, O.compatible U d N y x → ∀ i ≤ N, O.clearance U t I J ≤ |O.sampled U t I J (y i)-x i-t|

def obstruction : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N y q, O.ramp U d N y q ∧
    ∀ u, steps I J N u → ∃ z, |z| ≤ min O.error U ∧
      ∃ i ≤ N, |u i-shift q z i-t| ≤ O.clearance U t I J + ε

end Diagnostic

def CurrentStepsTarget : Prop :=
  ∀ {Y : Type} (O : Diagnostic Y) (U t I J d : ℝ), O.exactOn U →
    0 ≤ U → 0 ≤ I → 0 ≤ J → 0 < d → O.achieves U t I J d ∧ O.obstruction U t I J d

end Fusion.Geometry
