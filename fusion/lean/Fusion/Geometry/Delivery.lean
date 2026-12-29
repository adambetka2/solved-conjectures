module

public import Fusion.Geometry.Plate
public import Fusion.Transport.Exposure

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Transport

structure Delivery where
  left : ℝ
  right : ℝ
  wall : ℝ
  left_nonneg : 0 ≤ left
  right_nonneg : 0 ≤ right
  wall_nonneg : 0 ≤ wall
  total : left + right + wall = 1

structure Limits where
  power : ℝ
  area : ℝ
  wallArea : ℝ
  peakAverage : ℝ
  wallAverage : ℝ
  capture : ℝ
  redistribution : ℝ
  input : 0 < power
  target : 0 < area
  vessel : 0 < wallArea
  thermal : 0 < peakAverage
  material : 0 < wallAverage
  fraction : capture ∈ Ioc 0 1
  budget : 0 ≤ redistribution

namespace Limits

variable (B : Limits)

def α : ℝ := B.area * B.peakAverage / B.power

def γ : ℝ := B.wallArea * B.wallAverage / B.power

def β : ℝ := min B.γ (1 - B.capture)

def safe (d : Delivery) : Prop :=
  B.power * d.left / B.area ≤ B.peakAverage ∧ B.power * d.right / B.area ≤ B.peakAverage ∧
  B.power * d.wall / B.wallArea ≤ B.wallAverage ∧ B.capture ≤ d.left + d.right

def route (l r q : ℝ) (d : Delivery) : Prop :=
  |d.left - l| ≤ B.redistribution ∧ |d.right - r| ≤ B.redistribution ∧
    |d.wall - q| ≤ B.redistribution

def allowed (l r q : ℝ) : Prop :=
  min 1 (l + B.redistribution) ≤ B.α ∧ min 1 (r + B.redistribution) ≤ B.α ∧
    min 1 (q + B.redistribution) ≤ B.β

def hotter (D : ℝ) : ℝ :=
  max (B.power * ((1 + D) / 2) / B.area) (B.power * ((1 - D) / 2) / B.area) /
    B.peakAverage - 1

end Limits

structure Hardware where
  P : Pulse
  C : Plate
  ℓ : ℝ
  guide : 0 < ℓ
  outward : C.δ < P.R

def escapeCeiling (c : Cell) (g : ℝ) : ℝ :=
  (c.N ^ 2 + c.difference + c.uniformBudget g) / c.M ^ 2

def escapeFloor (c : Cell) (g : ℝ) : ℝ :=
  1 - (c.M ^ 2 - c.difference + c.uniformBudget g) / c.N ^ 2

namespace Hardware

variable (D : Hardware) (S : Section) (B : Limits)

def box : Prop :=
  D.P.fits S ∧ S.L + S.T + S.M * (S.F + S.I) + S.M * (D.P.w + D.P.b) ≤ D.C.Q

def matchesCell (m A Z u : ℝ) (c : Cell) : Prop :=
  c.a = layer D.P.a₀ m ∧ c.R = D.P.R ∧ c.Q = D.C.Q ∧ c.p = D.P.p ∧
    c.b = D.P.b ∧ c.w = D.P.w ∧ c.d = S.demand m A Z - u ∧
    c.c = S.L + m * (A - u) - Z ∧ c.m = m

def solution (m : ℝ) {c : Cell} (K : Coefficients c) (F : Flux c) : Prop :=
  K.normalized (layer D.ℓ m) ∧ K.V = 0 ∧ F.steady K

def outcome (m A Z u : ℝ) (c : Cell) (K : Coefficients c) (F : Flux c) (d : Delivery) : Prop :=
  D.matchesCell S m A Z u c ∧ D.solution m K F ∧ B.route (load F.plus) (load F.minus) F.escape d

def secure (m A Z u : ℝ) : Prop :=
  D.C.captures D.P.R m (A - u) Z ∧
    ∀ c K F d, D.outcome S B m A Z u c K F d → B.safe d

def works (σ h x₀ : ℝ) (f : ℝ → ℝ) : Prop :=
  S.admissible f ∧ ∀ m A Z e : ℝ, S.state m A Z → |e| ≤ σ →
    D.secure S B m A Z (f (Section.reading x₀ h m A e))

def defect (t : ℝ) : ℝ :=
  let g := layer D.ℓ t
  3 * ((D.P.R ^ 2 + D.C.Q ^ 2) / (4 * g ^ 2 * (1 - penalty g D.P.R D.C.Q))) /
    angle (layer D.P.a₀ t) D.P.R

def inner (t : ℝ) : ℝ := 2 * B.α - 1 - 2 * B.redistribution - D.defect t

def outer (t : ℝ) : ℝ :=
  2 * B.α - 1 + 2 * B.β - 4 * B.redistribution + D.defect t

def wallCheck (bound : Cell → ℝ → ℝ) (σ h x₀ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ m A Z e : ℝ, S.state m A Z → |e| ≤ σ → ∀ c,
    D.matchesCell S m A Z (f (Section.reading x₀ h m A e)) c →
      bound c (layer D.ℓ m) + B.redistribution ≤ B.β

def adverse (σ h x₀ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ m A Z e : ℝ, S.state m A Z ∧ |e| ≤ σ ∧
    let u := f (Section.reading x₀ h m A e)
    ∃ c K F d, D.outcome S B m A Z u c K F d ∧
      (¬D.C.captures D.P.R m (A - u) Z ∨ ¬B.safe d)

end Hardware

def RoutingTarget : Prop :=
  ∀ B : Limits, (∀ D : ℝ, B.hotter D = (1 + |D|) / (2 * B.α) - 1) ∧
    ∀ l r q : ℝ, 0 ≤ l → 0 ≤ r → 0 ≤ q → l + r + q = 1 →
      ((∀ d : Delivery, B.route l r q d → B.safe d) ↔ B.allowed l r q)

def RealizationTarget : Prop :=
  ∀ (D : Hardware) (S : Section) (B : Limits),
    (D.box S ↔ ∀ m A Z u, S.state m A Z → |u| ≤ S.I →
      ∃ c K F d, D.outcome S B m A Z u c K F d) ∧
    (∀ m A Z u c, D.matchesCell S m A Z u c → ∀ x : ℝ,
      c.sourceY (coordinate m A Z u x S.L) = stable m A Z u x S.L) ∧
    ∀ m A Z u c K F d, D.outcome S B m A Z u c K F d →
      escapeFloor c (layer D.ℓ m) ≤ F.escape ∧ F.escape ≤ escapeCeiling c (layer D.ℓ m) ∧
        |load F.plus - load F.minus - D.P.signed m (S.demand m A Z - u)| ≤ F.escape + D.defect |m|

def OperationTarget : Prop :=
  ∀ (D : Hardware) (S : Section) (B : Limits) (σ H h : ℝ),
    D.box S → 0 ≤ σ → h ∈ Icc 0 H → S.wide σ H →
    ((∀ t ∈ Icc 0 S.M, 0 ≤ D.inner B t) → D.C.test D.P S (D.inner B) σ h →
      D.wallCheck S B escapeCeiling σ h 0 S.command → D.works S B σ h 0 S.command) ∧
    (B.α < 1 → (∀ t ∈ Icc 0 S.M, 0 ≤ D.outer B t) →
      (∀ x₀ f, D.works S B σ h x₀ f → D.C.test D.P S (D.outer B) σ h ∧
        D.wallCheck S B escapeFloor σ h x₀ f) ∧
      ∀ x₀ f, S.admissible f →
        (¬D.C.test D.P S (D.outer B) σ h ∨ ¬D.wallCheck S B escapeFloor σ h x₀ f) →
          D.adverse S B σ h x₀ f)

end Fusion.Geometry
