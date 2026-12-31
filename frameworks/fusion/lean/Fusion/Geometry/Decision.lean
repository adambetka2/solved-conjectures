module

public import Fusion.Geometry.Delivery

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Transport

structure Shot (S : Section) where
  m : ℝ
  A : ℝ
  Z : ℝ
  u : ℝ
  state : S.state m A Z
  current : |u| ≤ S.I

abbrev Options (S : Section) := Set (Set (Shot S))

namespace Section

variable (S : Section)

def informedCases : Options S :=
  {E | ∃ f : ℝ → ℝ → ℝ → ℝ, (∀ m A Z, |f m A Z| ≤ S.I) ∧
    E = {p : Shot S | p.u = f p.m p.A p.Z}}

def measuredCases (σ h : ℝ) : Options S :=
  {E | ∃ x₀ f, S.admissible f ∧
    E = {p : Shot S | ∃ e, |e| ≤ σ ∧ p.u = f (Section.reading x₀ h p.m p.A e)}}

def fixedCases : Options S :=
  {E | ∃ u, |u| ≤ S.I ∧ E = {p : Shot S | p.u = u}}

end Section

namespace Limits

variable (B : Limits)

def severity (d : Delivery) : ℝ :=
  max (max (d.left / B.α - 1) (d.right / B.α - 1))
    (max (d.wall / B.γ - 1) (B.capture - d.left - d.right))

def hot (l : ℝ) : ℝ := min 1 (l + B.redistribution) / B.α - 1

def leak (q : ℝ) : ℝ :=
  max (min 1 (q + B.redistribution) / B.γ - 1) (B.capture + min 1 (q + B.redistribution) - 1)

def robust (l r q : ℝ) : ℝ := max (max (B.hot l) (B.hot r)) (B.leak q)

def baseline (x : ℝ) : ℝ := max (B.hot ((1 + x) / 2)) (B.leak 0)

end Limits

namespace Hardware

variable (D : Hardware) (S : Section) (B : Limits)

def sourceHeight : ℝ := S.L + S.T + S.M * (S.F + S.I) + S.M * (D.P.w + D.P.b)

def radialCap : ℝ :=
  (D.P.R ^ 2 + D.C.Q ^ 2) / (4 * D.ℓ ^ 2 * (1 - penalty D.ℓ D.P.R D.C.Q))

def defectCap : ℝ := 3 * D.radialCap / angle (layer D.P.a₀ S.M) D.P.R

def budgetCap : ℝ :=
  2 * (1 + 3 * (angle D.P.a₀ D.P.R + angle D.P.a₀ D.C.Q)) * D.radialCap

def wallCap : ℝ :=
  min 1 (((angle D.P.a₀ D.P.R) ^ 2 + (angle D.P.a₀ (D.sourceHeight S)) ^ 2 + D.budgetCap) /
    (angle (layer D.P.a₀ S.M) D.C.Q) ^ 2)

def lowerCost : ℝ := (D.defectCap S / 2 + D.wallCap S) / B.α

def upperCost : ℝ :=
  max (D.defectCap S / (2 * B.α)) (max (D.wallCap S / B.γ) (D.wallCap S))

def spacious : Prop :=
  D.P.R + S.M * D.C.Q + S.F + S.I + 2 * S.M * S.T < D.C.D ∧
    S.M * D.C.D + S.M * (S.F + S.I) + S.T + D.C.Q ≤ D.C.B

def contact {S : Section} (p : Shot S) : Prop := D.C.captures D.P.R p.m (p.A - p.u) p.Z

def clear : Prop := ∀ p : Shot S, D.contact p

def available {S : Section} (X : Options S) : Prop :=
  (∀ E ∈ X, E.Nonempty) ∧ ∃ E ∈ X, ∀ p ∈ E, D.contact p

def idealBounds {S : Section} (X : Options S) : Set ℝ :=
  {z | ∃ E ∈ X, ∀ p ∈ E, D.contact p ∧ B.baseline (D.P.loss S p.m p.A p.Z p.u) ≤ z}

def bounds {S : Section} (X : Options S) : Set ℝ :=
  {z | ∃ E ∈ X, ∀ p ∈ E, D.contact p ∧
    ∀ c K F d, D.outcome S B p.m p.A p.Z p.u c K F d → B.severity d ≤ z}

def comparison {S : Section} (X : Options S) : ℝ := sInf (D.idealBounds B X)

def value {S : Section} (X : Options S) : ℝ := sInf (D.bounds B X)

def price (σ h : ℝ) : ℝ := D.value B (S.measuredCases σ h) - D.value B S.informedCases

end Hardware

def LossTarget : Prop :=
  ∀ B : Limits, (∀ d, B.safe d ↔ B.severity d ≤ 0) ∧
    ∀ l r q : ℝ, 0 ≤ l → 0 ≤ r → 0 ≤ q → l + r + q = 1 →
      IsGreatest {z : ℝ | ∃ d, B.route l r q d ∧ z = B.severity d} (B.robust l r q)

def EstimateTarget : Prop :=
  ∀ (D : Hardware) (S : Section) (B : Limits), D.box S →
    (∀ p : Shot S, ∀ c K F, D.matchesCell S p.m p.A p.Z p.u c → D.solution p.m (c := c) K F →
      D.defect |p.m| ≤ D.defectCap S ∧ F.escape ≤ D.wallCap S ∧
      B.baseline (D.P.loss S p.m p.A p.Z p.u) - D.lowerCost S B ≤
        B.robust (load F.plus) (load F.minus) F.escape ∧
      B.robust (load F.plus) (load F.minus) F.escape ≤
        B.baseline (D.P.loss S p.m p.A p.Z p.u) + D.upperCost S B) ∧
    ∀ X : Options S, D.available X →
      (D.idealBounds B X).Nonempty ∧ BddBelow (D.idealBounds B X) ∧
      (D.bounds B X).Nonempty ∧ BddBelow (D.bounds B X) ∧
      D.comparison B X - D.lowerCost S B ≤ D.value B X ∧
      D.value B X ≤ D.comparison B X + D.upperCost S B

def DecisionTarget : Prop :=
  ∀ (D : Hardware) (S : Section) (B : Limits), D.box S →
    (D.spacious S → D.clear S) ∧
    ∀ (σ H h : ℝ), 0 ≤ σ → h ∈ Icc 0 H → S.wide σ H →
      (D.available S.fixedCases →
        D.value B S.informedCases ≤ D.value B (S.measuredCases σ h) ∧
        D.value B (S.measuredCases σ h) ≤ D.value B S.fixedCases) ∧
      (D.clear S →
        IsLeast (D.idealBounds B S.informedCases) (B.baseline (D.P.informed S)) ∧
        IsLeast (D.idealBounds B (S.measuredCases σ h)) (B.baseline (D.P.one S σ h)) ∧
        IsLeast (D.idealBounds B S.fixedCases) (B.baseline (D.P.blind S)) ∧
        |D.price S B σ h - (B.baseline (D.P.one S σ h) - B.baseline (D.P.informed S))| ≤
          D.lowerCost S B + D.upperCost S B)

end Fusion.Geometry
