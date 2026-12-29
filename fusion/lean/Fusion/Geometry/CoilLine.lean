module

public import Fusion.Geometry.CurvedChoice
public import Fusion.Transport.Resolution

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport

structure CoilLine where
  A : ℝ
  Z : ℝ
  U : ℝ
  size : 0 ≤ U

namespace CoilLine

variable (X : CoilLine) (S : Section) (P : Pulse) (k ξ : ℝ)

def normal : ℝ := X.A + adjoint S.M * ξ

def tangent : ℝ := X.Z + gain S.M * ξ

def enclosed : Prop :=
  |X.A| + adjoint S.M * X.U ≤ S.F ∧ |X.Z| + gain S.M * X.U ≤ S.T

def baseX : ℝ := S.demand S.M X.A X.Z

def baseY : ℝ := S.L + S.M * X.A - X.Z

def slope (z : ℝ) : ℝ :=
  ((1 - S.M) * wave k (X.baseX S + X.baseY S + (1 - S.M) * z) -
    (1 + S.M) * (X.baseX S - X.baseY S + (1 + S.M) * z)) / 2

def offset : ℝ :=
  -(X.slope S k (-(P.w + P.b)) + X.slope S k (P.w + P.b)) / (2 * (1 + S.M))

def radius : ℝ :=
  (X.slope S k (-(P.w + P.b)) - X.slope S k (P.w + P.b)) / (2 * (1 + S.M))

end CoilLine

structure Diagnostic (Y : Type) where
  report : ℝ → Y → Prop
  estimate : Y → ℝ
  error : ℝ

namespace Diagnostic

variable {Y : Type} (O : Diagnostic Y) (X : CoilLine) (S : Section) (J : Access) (k t I : ℝ)

def exactOn (U : ℝ) : Prop :=
  0 ≤ O.error ∧
  (∀ ξ, |ξ| ≤ U → ∀ y, O.report ξ y → |O.estimate y - ξ| ≤ O.error) ∧
  ∀ q : ℝ, ∃ y, ∀ ξ, |ξ| ≤ U → |ξ - q| ≤ O.error → O.report ξ y

def full : Diagnostic ℝ := ⟨fun ξ y => y = ξ,id,0⟩

def fixed : Diagnostic Unit := ⟨fun _ _ => True,fun _ => 0,X.U⟩

def tilted : Diagnostic ℝ :=
  ⟨fun ξ y => |y - S.rotated k (X.normal S ξ) (X.tangent S ξ)| ≤ J.total,
    fun y => √(1 + S.M ^ 2) * (y - S.rotated k X.A X.Z), √(1 + S.M ^ 2) * J.total⟩

def scanned : Diagnostic Scan :=
  ⟨fun ξ p => S.records J k p (X.normal S ξ) (X.tangent S ξ),
    fun p => (p 0 0 0 - (Magnet.mk k S.M X.A X.Z 0).U 0 0) / adjoint S.M, J.total / adjoint S.M⟩

def ambiguity (U : ℝ) : ℝ := min O.error (U - |t|)

def command (U : ℝ) (y : Y) : ℝ :=
  if 0 ≤ (if O.error ≤ U - |t| then O.estimate y else 0) + t then -I else I

end Diagnostic

def FocalSensingTarget : Prop :=
  (∀ (X : CoilLine) (S : Section) (J : Access) (k : ℝ), 0 < S.M → 0 < k → X.enclosed S →
    (∀ ξ, |ξ| ≤ X.U → S.state S.M (X.normal S ξ) (X.tangent S ξ)) ∧
    Diagnostic.full.exactOn X.U ∧ (Diagnostic.fixed X).exactOn X.U ∧
    (Diagnostic.tilted X S J k).exactOn X.U ∧ (Diagnostic.scanned X S J k).exactOn X.U) ∧
  ∀ {Y : Type} (O : Diagnostic Y) (U t I : ℝ), 0 ≤ U → 0 ≤ I → O.exactOn U →
    let z := O.ambiguity t U
    (∀ y, |O.command t I U y| = I) ∧
    (∀ ξ, |ξ| ≤ U → ∀ y, O.report ξ y → I - z ≤ |O.command t I U y - ξ - t|) ∧
    ∃ y, ∀ u, |u| ≤ I → ∃ ξ, |ξ| ≤ U ∧ O.report ξ y ∧ |u - ξ - t| ≤ max 0 (I - z)

def FocalShapeTarget : Prop :=
  ∀ (D : Hardware) (S : Section) (X : CoilLine) (k ξ u : ℝ) (c : Cell), 0 < S.M → 0 < k →
    D.P.b ≤ D.P.w → X.enclosed S → |ξ| ≤ X.U → |u| ≤ S.I →
    D.bendMatch S (X.normal S ξ) (X.tangent S ξ) u c →
    let f := X.radius S D.P k
    let t := X.offset S D.P k
    let r := D.P.w + D.P.b
    let j := deriv (Island.sampleLabel c k)
    (∀ z, j (c.d + z) = X.slope S k z + (1 + S.M) * (u - ξ)) ∧
    j (c.d - r) = (1 + S.M) * (u - ξ - t + f) ∧
    j (c.d + r) = (1 + S.M) * (u - ξ - t - f) ∧
    2 * S.M * r / (1 + S.M) ≤ f ∧ f ≤ 2 * r / (1 + S.M) ∧
    (∀ v, 0 ≤ v → v ≤ f → |u - ξ - t| ≤ f - v →
      ∃ z, |z - c.d| ≤ r - (1 + S.M) * v / 2 ∧ j z = 0) ∧
    (∀ v, 0 ≤ v → f + v ≤ |u - ξ - t| →
      (j (c.d - r) ≤ 0 ∨ 0 ≤ j (c.d + r)) ∧
      ∀ x, |x - c.d| ≤ r → (1 + S.M) * v ≤ |j x|)

end Fusion.Geometry
