module

public import Fusion.Geometry.FixedCost
public import Fusion.Transport.Axis

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set

namespace Hardware

variable (D : Hardware) (S : Section) (B : Limits)

def extended (m : ℝ) (c : Cell) (σ : ℝ) : ℝ := c.extended (1 / (layer D.ℓ m) ^ 2) σ

def extendedLoss (m : ℝ) (c : Cell) : ℝ :=
  B.robust (D.extended m c 1) (D.extended m c (-1)) (1 - D.extended m c 0)

def extendedBounds {S : Section} (X : Options S) : Set ℝ :=
  {z | ∃ E ∈ X, ∀ p ∈ E, D.contact p ∧
    ∀ c, D.matchesCell S p.m p.A p.Z p.u c → D.extendedLoss B p.m c ≤ z}

def extendedValue {S : Section} (X : Options S) : ℝ := sInf (D.extendedBounds B X)

def tracks (e : ℝ) : Prop :=
  ∀ p : Shot S, ∀ c K F, D.matchesCell S p.m p.A p.Z p.u c → D.solution p.m (c := c) K F →
    ∀ σ, branch σ → |F.observed σ - D.extended p.m c σ| ≤ e

def follows (e : ℝ) : Prop :=
  D.tracks S e ∧
  (∀ p : Shot S, ∀ c K F, D.matchesCell S p.m p.A p.Z p.u c → D.solution p.m (c := c) K F →
    |B.robust (load F.plus) (load F.minus) F.escape - D.extendedLoss B p.m c| ≤ B.margin e) ∧
  ∀ X : Options S, D.available X →
    (D.extendedBounds B X).Nonempty ∧ BddBelow (D.extendedBounds B X) ∧
    (D.bounds B X).Nonempty ∧ BddBelow (D.bounds B X) ∧
    |D.value B X - D.extendedValue B X| ≤ B.margin e

end Hardware

def AxisValueTarget : Prop :=
  ∀ (D : Hardware) (S : Section) (B : Limits), D.box S → (0 < D.P.p ∨ 0 < D.P.w) →
    (∀ a (ha : 0 < a) (X : Options S),
      (D.narrow a ha).extendedBounds B X = D.extendedBounds B X) ∧
    (∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ a (ha : 0 < a), a ≤ A →
      (D.narrow a ha).follows S B ε ∧
      ∀ X Y : Options S, D.available X → D.available Y →
        |((D.narrow a ha).value B X - (D.narrow a ha).value B Y) -
          (D.extendedValue B X - D.extendedValue B Y)| ≤ 2 * B.margin ε) ∧
    (S.T < S.L → ∀ p : Shot S, ∀ c, D.matchesCell S p.m p.A p.Z p.u c →
      ∀ σ, branch σ → D.pressure p.m c σ = D.extended p.m c σ) ∧
    ∀ ρ h k, D.regularBand S ρ h k → D.follows S B (D.fixedError S ρ h)

end Fusion.Geometry
