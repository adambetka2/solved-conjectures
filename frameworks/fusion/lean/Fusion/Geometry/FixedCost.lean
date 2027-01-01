module

public import Fusion.Geometry.Decision
public import Fusion.Geometry.Source
public import Fusion.Transport.Resistance

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set

def Limits.margin (B : Limits) (e : ℝ) : ℝ := max (e / B.α) (max (e / B.γ) e)

namespace Hardware

variable (D : Hardware) (S : Section) (B : Limits)

def narrow (a : ℝ) (ha : 0 < a) : Hardware :=
  { D with P := { D.P with a₀ := a, layer_pos := ha } }

def distanceSum : ℝ := S.F + S.I + D.P.w + D.P.b

def lowerHeight : ℝ := S.L - S.T - S.M * D.distanceSum S

def regularBand (ρ h k : ℝ) : Prop :=
  ρ ∈ Ioc 0 (D.P.R * D.C.Q) ∧ h ∈ Ioc 0 1 ∧ 0 < k ∧
  (2 * k ≤ D.P.w * h ∨ 0 < D.P.p ∧ 2 * k ≤ D.P.b * h ^ D.P.p) ∧ 2 * ρ ≤ D.C.Q * k ∧
  ((S.T < S.L ∧ 4 * D.distanceSum S * ρ ≤ (S.L - S.T) * k ^ 2) ∨ 2 * ρ ≤ D.lowerHeight S * k)

def guideFactor : ℝ := 1 + (D.P.R ^ 2 + D.C.Q ^ 2) / D.ℓ ^ 2

def conductanceCost : ℝ :=
  (secondRatio D.guideFactor + 2016) * (D.guideFactor ^ 2 * (D.P.R ^ 2 + D.C.Q ^ 2) / 4)

def fixedError (ρ h : ℝ) : ℝ :=
  4 * h + D.conductanceCost * (layer D.P.a₀ S.M / ρ) ^ 2

def rateFactor : ℝ := 4 + D.conductanceCost * (Real.sqrt (1 + S.M ^ 2) / D.P.R) ^ 2

def pressure (m : ℝ) (c : Cell) (σ : ℝ) : ℝ := c.reference (1 / (layer D.ℓ m) ^ 2) σ

def referenceLoss (m : ℝ) (c : Cell) : ℝ :=
  B.robust (D.pressure m c 1) (D.pressure m c (-1)) (1 - D.pressure m c 0)

def referenceBounds {S : Section} (X : Options S) : Set ℝ :=
  {z | ∃ E ∈ X, ∀ p ∈ E, D.contact p ∧
    ∀ c, D.matchesCell S p.m p.A p.Z p.u c → D.referenceLoss B p.m c ≤ z}

def referenceValue {S : Section} (X : Options S) : ℝ := sInf (D.referenceBounds B X)

def approximates (e : ℝ) : Prop :=
  (∀ p : Shot S, ∀ c K F, D.matchesCell S p.m p.A p.Z p.u c → D.solution p.m (c := c) K F →
    (∀ σ, branch σ → |F.observed σ - D.pressure p.m c σ| ≤ e) ∧
    |B.robust (load F.plus) (load F.minus) F.escape - D.referenceLoss B p.m c| ≤ B.margin e) ∧
  ∀ X : Options S, D.available X →
    (D.referenceBounds B X).Nonempty ∧ BddBelow (D.referenceBounds B X) ∧
    (D.bounds B X).Nonempty ∧ BddBelow (D.bounds B X) ∧
    |D.value B X - D.referenceValue B X| ≤ B.margin e

end Hardware

def FixedCostTarget : Prop :=
  (∀ (c : Cell) (ρ h k : ℝ), 0 < ρ → h ∈ Ioc 0 1 → 0 < k → labelWidth c h k →
    2 * ρ ≤ c.Q * k → c.cornerMass ρ ≤ 2 * h) ∧
  ∀ (D : Hardware) (S : Section) (B : Limits), D.box S →
    (∀ (a : ℝ) (ha : 0 < a), (D.narrow a ha).box S ∧
      (∀ X : Options S, (D.narrow a ha).available X ↔ D.available X) ∧
      (∀ X : Options S, (D.narrow a ha).referenceBounds B X = D.referenceBounds B X) ∧
      ∀ p : Shot S, ∀ c c', D.matchesCell S p.m p.A p.Z p.u c →
        (D.narrow a ha).matchesCell S p.m p.A p.Z p.u c' →
        ∀ σ, (D.narrow a ha).pressure p.m c' σ = D.pressure p.m c σ) ∧
    ∀ ρ h k, D.regularBand S ρ h k → D.approximates S B (D.fixedError S ρ h)

def FixedRateTarget : Prop :=
  ∀ (D : Hardware) (S : Section) (B : Limits), D.box S →
    ∀ n j : ℕ, (n = 1 ∧ 0 < D.P.w ∨ n = D.P.p ∧ 0 < n) →
      (j = 2 ∧ S.T < S.L ∨ j = 1 ∧ 0 < D.lowerHeight S) →
      ∃ a₁ : ℝ, 0 < a₁ ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ (a : ℝ) (ha : 0 < a),
        a ≤ a₁ * t ^ (2 * j * n + 1) →
        (D.narrow a ha).approximates S B (D.rateFactor S * t ^ 2) ∧
        ∀ X Y : Options S, D.available X → D.available Y →
          |((D.narrow a ha).value B X - (D.narrow a ha).value B Y) -
            (D.referenceValue B X - D.referenceValue B Y)| ≤ 2 * B.margin (D.rateFactor S * t ^ 2)

end Fusion.Geometry
