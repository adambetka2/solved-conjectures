module

public import Fusion.Geometry.Decision

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set

namespace Section

variable (S : Section)

def obstruction (r : ℝ) : ℝ :=
  max (S.T * S.M)
    (((S.L + S.T) * S.M * shear r - (S.L - S.T) * r * shear S.M) / (shear S.M + shear r))

def reduced (σ : ℝ) : ℝ := S.F + S.L * S.M - σ

def railCommand (J : Access) (v : (Fin 2 → ℝ) × (Fin 0 → ℝ)) : ℝ :=
  max (-S.reduced J.total) (min (S.reduced J.total)
    (S.steering J.endpoints silent (fun _ => J.total + S.T * S.M) v))

def ready (J : Access) (r : ℝ) : Prop :=
  r ∈ Ioo 0 S.M ∧ J.J = 0 ∧ S.wide J.total J.H ∧
    S.F + S.L * S.M ≤ S.I + J.total ∧ J.railTest S

end Section

namespace Pulse

variable (P : Pulse) (S : Section)

def oneFloor (σ r : ℝ) : ℝ := P.scale (σ + S.obstruction r) / ratio S

def railCeiling (σ : ℝ) : ℝ := ratio S * P.scale (σ + S.T * S.M)

end Pulse

namespace Hardware

variable (D : Hardware) (S : Section) (B : Limits)

def separation (J : Access) (r : ℝ) : Prop :=
  B.baseline (D.P.railCeiling S J.total) + D.upperCost S B < 0 ∧
    D.lowerCost S B < B.baseline (D.P.oneFloor S J.total r)

def fails (m A Z u : ℝ) : Prop :=
  (∃ c K F d, D.outcome S B m A Z u c K F d ∧ 0 < B.severity d) ∧
  ∀ c K F, D.matchesCell S m A Z u c → D.solution m (c := c) K F →
    ∃ d, B.route (load F.plus) (load F.minus) F.escape d ∧ 0 < B.severity d

def pair (J : Access) : Prop :=
  ∀ x₀ h : ℝ, h ∈ Icc 0 J.H → ∃ m A Z e : ℝ,
    S.state m A Z ∧ S.state (-m) (-A) Z ∧ |e| ≤ J.total ∧
    Section.reading x₀ h m A e = Section.reading x₀ h (-m) (-A) (-e) ∧
    ∀ u : ℝ, |u| ≤ S.I → D.fails S B m A Z u ∨ D.fails S B (-m) (-A) Z u

def rail (J : Access) : Prop :=
  S.reduced J.total ∈ Icc 0 S.I ∧
  (∀ v, |S.railCommand J v| ≤ S.reduced J.total) ∧
  (∀ v m A Z, S.compatible J.endpoints silent v m A Z →
    let u := S.railCommand J v
    |S.demand m A Z - u| ≤ J.total + S.T * S.M ∧ D.secure S B m A Z u ∧
      ∀ c K F d, D.outcome S B m A Z u c K F d → B.severity d < 0) ∧
  (∀ (I : ℝ) (f : (Fin 2 → ℝ) × (Fin 0 → ℝ) → ℝ), (∀ v, |f v| ≤ I) →
    (∀ v m A Z, S.compatible J.endpoints silent v m A Z →
      |S.demand m A Z - f v| ≤ J.total + S.T * S.M) → S.reduced J.total ≤ I)

def separates (J : Access) (r : ℝ) : Prop :=
  D.box S ∧ D.clear S ∧ S.ready J r ∧ D.separation S B J r ∧ D.pair S B J ∧ D.rail S B J

end Hardware

def DiagnosticTarget : Prop :=
  ∀ (D : Hardware) (S : Section) (B : Limits) (J : Access) (r : ℝ), D.box S →
    D.clear S → S.ready J r → D.separation S B J r → D.separates S B J r

def EnvelopeTarget : Prop :=
  ∀ (P : Pulse) (S : Section) (B : Limits) (δ η ξ : ℝ), P.fits S →
    δ ∈ Ico 0 P.R → 0 ≤ η → 0 < ξ →
    ∃ D : Hardware, D.P = P ∧ D.C.δ = δ ∧ D.C.η = η ∧ D.box S ∧ D.spacious S ∧
      D.lowerCost S B < ξ ∧ D.upperCost S B < ξ

def BenchmarkTarget : Prop :=
  ∀ (P : Pulse) (S : Section) (H r : ℝ), P.fits S → (P.p = 1 ∨ P.p = 2) → S.T = 0 →
    r ∈ Ioo 0 S.M → H * shear S.M < S.F → S.F + S.L * S.M ≤ S.I →
    S.L * (1 + S.M ^ 2) ^ 2 ≤ 2 * H * (1 - S.M ^ 2) →
    ∀ power area wallArea wallAverage capture δ η : ℝ, 0 < power → 0 < area →
      0 < wallArea → 0 < wallAverage → capture ∈ Ioo 0 1 → δ ∈ Ico 0 P.R → 0 ≤ η →
    ∃ (D : Hardware) (B : Limits) (ζ : ℝ), D.P = P ∧ D.C.δ = δ ∧ D.C.η = η ∧
      B.power = power ∧ B.area = area ∧ B.wallArea = wallArea ∧ B.wallAverage = wallAverage ∧
      B.capture = capture ∧ 0 < B.redistribution ∧ B.α < 1 ∧ 0 < ζ ∧
      ∀ J : Access, J.J = 0 → J.H = H → J.total ≤ ζ → D.separates S B J r

end Fusion.Geometry
