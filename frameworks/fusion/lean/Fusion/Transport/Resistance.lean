module

public import Fusion.Transport.Label

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Filter Topology

variable {S : Cell}

def Coefficients.guided (K : Coefficients S) (θ : ℝ) : Prop :=
  ∀ z : Rect S, K.weight z = 1 / (1 + θ * (z.1.val ^ 2 + z.2.val ^ 2)) ∧
    K.variation z = -2 * θ * K.weight z ^ 2 * (z.1.val ^ 2 - z.2.val ^ 2)

def crossing (θ Q : ℝ) (x y : ℝ) : ℝ :=
  log Q - log y + θ * (1 - y ^ 2 / Q ^ 2) * (x ^ 2 + Q ^ 2) / 2

def resistance (θ R Q : ℝ) (t : ℝ) : ℝ :=
  log (R * Q) - log t + θ * (R ^ 2 + Q ^ 2) * (1 - t ^ 2 / (R * Q) ^ 2) / 2

def branch (σ : ℝ) : Prop := σ = 1 ∨ σ = -1 ∨ σ = 0

def share (θ R Q σ x y : ℝ) : ℝ :=
  if 0 < |x * y| ∧ |x * y| < R * Q ∧ (σ = 0 ∨ 0 < σ * x) then
    crossing θ Q x y / resistance θ R Q (x * y)
  else 0

def firstWeight (D : ℝ) : ℝ := 32 + 8 * D

def secondWeight (D : ℝ) : ℝ := 2016 + 16 * D * firstWeight D + 32 * D

def firstRatio (D : ℝ) : ℝ := firstWeight D + 8 * D

def secondRatio (D : ℝ) : ℝ := secondWeight D + 16 * D * firstWeight D + 32 * D

namespace Cell

variable (S : Cell)

def factor (θ : ℝ) : ℝ := 1 + θ * S.diameterSq

def cornerMass (ρ : ℝ) : ℝ :=
  S.incident fun x => lowLabel ρ (S.R * S.Q - |x * S.sourceY x|)

def reference (θ σ : ℝ) : ℝ :=
  S.incident fun x => share θ S.R S.Q σ x (S.sourceY x)

end Cell

namespace Flux

variable (F : Flux S)

def observed (σ : ℝ) : ℝ :=
  if σ = 0 then load F.plus + load F.minus else load (oriented F.plus F.minus σ)

def radial (θ V : ℝ) : ℝ :=
  S.factor θ ^ 2 * (S.diameterSq + 2 * (S.R + S.Q) * V * load F.heat) / 4

def cost (θ V ρ : ℝ) : ℝ :=
  (secondRatio (S.factor θ) + 2016) * F.radial θ V * (S.a / ρ) ^ 2 +
    (firstRatio (S.factor θ) + 32) * (S.R + S.Q) * V * load F.heat / ρ

def weighted : ℝ :=
  ∫ z : Rect S, z.1.val ^ 2 + z.2.val ^ 2 ∂(F.heat : Measure (Rect S))

end Flux

def ResistanceTarget : Prop :=
  (∀ (S : Cell) (K : Coefficients S) (g : ℝ), 0 < g → K.normalized g → K.guided (1 / g ^ 2)) ∧
  (∀ (S : Cell) (ρ : ℝ), 0 < ρ →
    (|S.d| + S.w + S.b) * (|S.c| + |S.m| * (S.w + S.b)) + 2 * ρ ≤ S.R * S.Q →
    S.cornerMass ρ = 0) ∧
  (∀ (S : Cell) (θ σ : ℝ), 0 ≤ θ → branch σ →
    (∀ z : Rect S, 0 ≤ share θ S.R S.Q σ z.1 z.2 ∧ share θ S.R S.Q σ z.1 z.2 ≤ 1) ∧
    0 ≤ S.reference θ σ ∧ S.reference θ σ ≤ 1) ∧
  ∀ (S : Cell) (K : Coefficients S) (F : Flux S) (θ ρ : ℝ), 0 ≤ θ → K.guided θ →
    F.steady K → 0 < ρ → ρ ≤ S.R * S.Q →
    F.weighted ≤ F.radial θ K.V ∧ ∀ σ, branch σ →
      |F.observed σ - S.reference θ σ| ≤ S.labelMass ρ + S.cornerMass ρ + F.cost θ K.V ρ

def SingularityTarget : Prop :=
  ∀ (S : ℕ → Cell) (K : ∀ i, Coefficients (S i)) (F : ∀ i, Flux (S i))
    (θ ρ : ℕ → ℝ) (R Q D : ℝ),
    (∀ i, (S i).R = R ∧ (S i).Q = Q ∧ (S i).factor (θ i) ≤ D ∧ 0 ≤ θ i ∧
      (K i).guided (θ i) ∧ (F i).steady (K i) ∧ 0 < ρ i ∧ ρ i ≤ R * Q) →
    Tendsto (fun i => (S i).a / ρ i) atTop (𝓝 0) →
    Tendsto (fun i => (K i).V * load (F i).heat / ρ i) atTop (𝓝 0) →
    Tendsto (fun i => (S i).labelMass (ρ i) + (S i).cornerMass (ρ i)) atTop (𝓝 0) →
    ∀ σ, branch σ →
      Tendsto (fun i => (F i).observed σ - (S i).reference (θ i) σ) atTop (𝓝 0)

end Fusion.Transport
