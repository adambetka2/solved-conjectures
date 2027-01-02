module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real

def shear (m : ℝ) : ℝ := 2 * m / (1 + m ^ 2)

def axial (m : ℝ) : ℝ := (1 - m ^ 2) / (1 + m ^ 2)

def normalField (m A u x y : ℝ) : ℝ := axial m * x + shear m * y + A - u

def tangentField (m Z x y : ℝ) : ℝ := shear m * x - axial m * y + Z

def coordinate (m A Z u x y : ℝ) : ℝ := x + m * y + A + m * Z - u

def residual (L m A u : ℝ) : ℝ := A + L * m - u

def layer (a₀ m : ℝ) : ℝ := a₀ * √(1 + m ^ 2)

structure Section where
  L : ℝ
  M : ℝ
  F : ℝ
  T : ℝ
  I : ℝ
  lever : 0 < L
  nonneg : 0 ≤ M
  small : M < 1
  normal : 0 ≤ F
  tangent : 0 ≤ T
  reach : 0 ≤ I

namespace Section

variable (S : Section)

def state (m A Z : ℝ) : Prop := |m| ≤ S.M ∧ |A| ≤ S.F ∧ |Z| ≤ S.T

def demand (m A Z : ℝ) : ℝ := A + (S.L + Z) * m

def command (v : ℝ) : ℝ := Set.projIcc (-S.I) S.I (neg_le_self S.reach) v

def extreme (t : ℝ) : ℝ := S.F + (S.L + S.T) * t

def offset (h t : ℝ) : ℝ := S.L * t - h * shear t

def radius (σ h t : ℝ) : ℝ :=
  max (S.extreme t - S.I) (σ + S.T * t + |S.offset h t|)

def wide (σ H : ℝ) : Prop := σ + H * shear S.M ≤ S.F

def admissible {Y : Type} (π : Y → ℝ) : Prop := ∀ y, |π y| ≤ S.I

def reading (x h m A e : ℝ) : ℝ := normalField m A 0 x h + e

def error (x h : ℝ) (π : ℝ → ℝ) (m A Z e : ℝ) : ℝ :=
  residual (S.L + Z) m A (π (reading x h m A e))

def single (σ H : ℝ) (W : ℝ → ℝ) : Prop :=
  ∃ (x h : ℝ) (π : ℝ → ℝ), h ∈ Icc 0 H ∧ S.admissible π ∧
    ∀ m A Z e : ℝ, S.state m A Z → |e| ≤ σ → |S.error x h π m A Z e| ≤ W |m|

def room (σ : ℝ) (W : ℝ → ℝ) (t : ℝ) : ℝ := W t - σ - S.T * t

def positionTest (σ H : ℝ) (W : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 S.M,
    S.extreme t - S.I ≤ W t ∧
    0 ≤ S.room σ W t ∧
    S.L * t - S.room σ W t ≤ H * shear t ∧
    ∀ q ∈ Icc 0 S.M,
      (S.L * t - S.room σ W t) * shear q ≤ (S.L * q + S.room σ W q) * shear t

def optimumHeight (r : ℝ) : ℝ :=
  S.L * (1 + r ^ 2) ^ 2 / (2 * (1 - r ^ 2))

def tangentHeight : ℝ := S.L * (1 + S.M ^ 2) / 2

def balanceHeight (r : ℝ) : ℝ :=
  (S.L - S.T) * (1 + r ^ 2) ^ 2 / (2 * (1 - r ^ 2))

def contact (r : ℝ) : Prop :=
  0 < r ∧ r < S.M ∧
  (S.L + S.T) * S.M - S.balanceHeight r * shear S.M =
    2 * (S.L - S.T) * r ^ 3 / (1 - r ^ 2)

def fitted (σ H h E : ℝ) : Prop :=
  h ∈ Icc 0 H ∧ S.admissible S.command ∧
  (∀ m A Z e : ℝ, S.state m A Z → |e| ≤ σ →
    |S.error 0 h S.command m A Z e| ≤ E) ∧
  (∀ x k : ℝ, k ∈ Icc 0 H → ∀ π : ℝ → ℝ, S.admissible π →
    ∃ m A Z e : ℝ, S.state m A Z ∧ |e| ≤ σ ∧ E ≤ |S.error x k π m A Z e|)

end Section

def SectionTarget : Prop :=
  ∀ (m A Z u x y a₀ b t : ℝ) (p : ℕ),
    normalField m A u x y + m * tangentField m Z x y = coordinate m A Z u x y ∧
    coordinate m A Z u (b * t ^ p) y = residual (y + Z) m A u + b * t ^ p ∧
    coordinate m A Z u (-(b * t ^ p)) y = residual (y + Z) m A u - b * t ^ p ∧
    (layer a₀ m) ^ 2 = a₀ ^ 2 * (1 + m ^ 2) ∧
    (normalField m A u x y - (A - u)) ^ 2 + (tangentField m Z x y - Z) ^ 2 = x ^ 2 + y ^ 2

def ProbeTarget : Prop :=
  ∀ (S : Section) (σ H : ℝ), 0 ≤ σ → 0 ≤ H → S.wide σ H →
    S.admissible S.command ∧
    (∀ h ∈ Icc 0 H,
      (∀ m A Z e : ℝ, S.state m A Z → |e| ≤ σ →
        |S.error 0 h S.command m A Z e| ≤ S.radius σ h |m|) ∧
      (∀ x : ℝ, ∀ π : ℝ → ℝ, S.admissible π → ∀ t ∈ Icc 0 S.M,
        ∃ m A Z e : ℝ, S.state m A Z ∧ |e| ≤ σ ∧ |m| = t ∧
          S.radius σ h t ≤ |S.error x h π m A Z e|)) ∧
    (∀ W : ℝ → ℝ, S.single σ H W ↔ S.positionTest σ H W)

def CubicTarget : Prop :=
  ∀ (S : Section) (σ H r : ℝ), 0 ≤ σ → 0 ≤ H → S.wide σ H → S.T = 0 →
    0 < r → r < 1 → S.M = 2 * r / (1 - r ^ 2) → S.optimumHeight r ≤ H →
      S.fitted σ H (S.optimumHeight r) (max (S.extreme S.M - S.I) (σ + S.L * S.M * r ^ 2))

def TangentTarget : Prop :=
  ∀ (S : Section) (σ H : ℝ), 0 ≤ σ → 0 ≤ H → S.wide σ H → S.tangentHeight ≤ H →
    (2 * S.L * S.M ^ 2 ≤ S.T * (1 + S.M ^ 2) →
      S.fitted σ H S.tangentHeight (max (S.extreme S.M - S.I) (σ + S.T * S.M))) ∧
    (S.T * (1 + S.M ^ 2) < 2 * S.L * S.M ^ 2 →
      (∃ r, S.contact r) ∧
      ∀ r, S.contact r →
        S.fitted σ H (S.balanceHeight r)
          (max (S.extreme S.M - S.I) (σ + 2 * (S.L - S.T) * r ^ 3 / (1 - r ^ 2))))

end Fusion.Geometry
