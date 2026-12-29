module

public import Fusion.Geometry.AxisValue
public import Fusion.Geometry.Diagnostic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set

namespace Section

variable (S : Section) (J : Access)

def endpointCases : Options S :=
  {E | ∃ f : (Fin 2 → ℝ) × (Fin 0 → ℝ) → ℝ, (∀ v, |f v| ≤ S.reduced J.total) ∧
    E = {p : Shot S | ∃ v, S.compatible J.endpoints silent v p.m p.A p.Z ∧ p.u = f v}}

end Section

namespace Hardware

variable (D : Hardware) (S : Section) (B : Limits) (J : Access)

def headroom (x s : ℝ) : Prop :=
  D.sourceHeight S < D.C.Q ∧
  s * (D.C.Q ^ 2 + D.P.R ^ 2 + 2 * D.ℓ ^ 2 * (1 + S.M ^ 2) * Real.log (D.P.R / x)) ≤
    D.C.Q ^ 2 - D.sourceHeight S ^ 2

def gapTest (r z x s τ e : ℝ) : Prop :=
  0 ≤ e ∧ 0 < τ ∧ z ∈ Ioo 0 1 ∧ 0 < x ∧ s ∈ Ioc 0 1 ∧
  D.headroom S x s ∧ x + D.P.w + (J.total + S.T * S.M) < D.P.b * z ^ D.P.p ∧
  (1 + z) / 2 + e + B.redistribution ≤ B.α * (1 - τ) ∧
  1 - (1 - z) * s + e + B.redistribution ≤ min (B.γ * (1 - τ)) (1 - B.capture - τ) ∧
  ((D.P.b + D.P.w ≤ J.total + S.obstruction r ∧
    B.α + B.β + (B.α + max B.γ 1) * τ + e + B.redistribution ≤ 1) ∨
    (D.P.b + D.P.w + x ≤ J.total + S.obstruction r ∧
    B.α * (1 + τ) + e + B.redistribution ≤ s))

def forced (τ m A Z u : ℝ) : Prop :=
  (∃ c K F d, D.outcome S B m A Z u c K F d) ∧
  ∀ c K F d, D.outcome S B m A Z u c K F d → τ ≤ B.severity d

def quantitativePair (τ : ℝ) : Prop :=
  ∀ x₀ h : ℝ, h ∈ Icc 0 J.H → ∃ m A Z e : ℝ,
    S.state m A Z ∧ S.state (-m) (-A) Z ∧ |e| ≤ J.total ∧
    Section.reading x₀ h m A e = Section.reading x₀ h (-m) (-A) (-e) ∧
    ∀ u : ℝ, |u| ≤ S.I → D.forced S B τ m A Z u ∨ D.forced S B τ (-m) (-A) Z u

def quantitativeRail (τ : ℝ) : Prop :=
  D.rail S B J ∧ ∀ v m A Z, S.compatible J.endpoints silent v m A Z →
    ∀ c K F d, D.outcome S B m A Z (S.railCommand J v) c K F d → B.severity d ≤ -τ

def gap (τ : ℝ) : Prop :=
  D.box S ∧ D.clear S ∧ 0 < τ ∧ D.quantitativePair S B J τ ∧ D.quantitativeRail S B J τ ∧
  D.available (S.endpointCases J) ∧
  D.value B S.informedCases ≤ D.value B (S.endpointCases J) ∧ D.value B (S.endpointCases J) ≤ -τ ∧
  ∀ h ∈ Icc 0 J.H, τ ≤ D.value B (S.measuredCases J.total h) ∧
    D.value B (S.measuredCases J.total h) ≤ D.value B S.fixedCases ∧ 2 * τ ≤ D.price S B J.total h

end Hardware

def GapTarget : Prop :=
  ∀ (D : Hardware) (S : Section) (B : Limits), D.box S → D.clear S →
  (∀ (J : Access) (r z x s τ e : ℝ), S.ready J r → D.gapTest S B J r z x s τ e →
    D.tracks S e → D.gap S B J τ) ∧
  (∀ (J : Access) (r z x s τ ρ h k : ℝ), S.ready J r → D.regularBand S ρ h k →
    D.gapTest S B J r z x s τ (D.fixedError S ρ h) → D.gap S B J τ) ∧
  ((0 < D.P.p ∨ 0 < D.P.w) → ∀ e : ℝ, 0 < e → ∃ a₁ : ℝ, 0 < a₁ ∧
    ∀ a (ha : 0 < a), a ≤ a₁ → ∀ (J : Access) (r z x s τ : ℝ), S.ready J r →
      D.gapTest S B J r z x s τ e → (D.narrow a ha).gap S B J τ)

def GuideFamilyTarget : Prop :=
  ∀ (S : Section) (H r R ℓ δ η : ℝ) (p : ℕ), S.T = 0 → 0 ≤ H → r ∈ Ioo 0 S.M →
    H * shear S.M < S.F → S.F + S.L * S.M ≤ S.I →
    S.L * (1 + S.M ^ 2) ^ 2 ≤ 2 * H * (1 - S.M ^ 2) →
    S.F + S.L * S.M + S.I + S.obstruction r ≤ R → 0 < ℓ → 0 < p → δ ∈ Ico 0 R → 0 ≤ η →
    ∀ power area wallArea wallAverage capture : ℝ, 0 < power → 0 < area →
      0 < wallArea → 0 < wallAverage → capture ∈ Ioo 0 1 →
    ∃ (D : Hardware) (B : Limits) (ζ τ a₁ : ℝ), D.P.R = R ∧ D.P.p = p ∧ D.ℓ = ℓ ∧
      D.C.δ = δ ∧ D.C.η = η ∧ D.spacious S ∧
      B.power = power ∧ B.area = area ∧ B.wallArea = wallArea ∧ B.wallAverage = wallAverage ∧
      B.capture = capture ∧ B.α = 3 / 4 ∧ τ = min (1 / 4) (min B.γ (1 - capture)) / 16 ∧
      B.redistribution = τ ∧ 0 < τ ∧ D.P.b = S.obstruction r / 2 ∧
      D.P.w = D.P.b * τ ^ p / 4 ∧ 0 < D.P.w ∧ ζ ∈ Ioc 0 D.P.w ∧ 0 < a₁ ∧
      D.headroom S D.P.w (1 - 4 * τ) ∧
      ∀ a (ha : 0 < a), a ≤ a₁ → ∀ J : Access, J.J = 0 → J.H = H → J.total ≤ ζ →
        S.ready J r ∧ D.gapTest S B J r τ D.P.w (1 - 4 * τ) τ τ ∧ (D.narrow a ha).gap S B J τ

end Fusion.Geometry
