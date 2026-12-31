module

public import MembranePressure.Quasiconvexity
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped Matrix.Norms.Frobenius
open MeasureTheory Set Filter Topology

namespace MembranePressure

def withThirdCol (ξ : Mat32) (a : Fin 3 → ℝ) : Mat33 :=
  Matrix.of fun i j =>
    match j with
    | ⟨0, _⟩ => ξ i 0
    | ⟨1, _⟩ => ξ i 1
    | ⟨2, _⟩ => a i

def pressureDensity (W : Mat33 → EReal) (π : ℝ) (F : Mat33) : EReal :=
  W F + ((π * F.det : ℝ) : EReal)

def reducedDensity (W : Mat33 → EReal) (ξ : Mat32) : EReal :=
  ⨅ a : Fin 3 → ℝ, W (withThirdCol ξ a)

def MembraneHypotheses (W : Mat33 → EReal) (p c₁ c₂ : ℝ) : Prop :=
  1 < p ∧ 0 < c₁ ∧ 0 < c₂ ∧
  Continuous W ∧
  (∀ F : Mat33, W F = ⊤ ↔ F.det ≤ 0) ∧
  (∀ F : Mat33, ((c₁ * ‖F‖ ^ p - c₂ : ℝ) : EReal) ≤ W F) ∧
  (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ F : Mat33, δ ≤ F.det → W F ≤ ((C * (1 + ‖F‖ ^ p) : ℝ) : EReal))

def FrameIndifferent (W : Mat33 → EReal) : Prop :=
  ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ F : Mat33, W (R * F) = W F

def Isotropic (W : Mat33 → EReal) : Prop :=
  ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
  ∀ Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
  ∀ F : Mat33, W (R * F * Q) = W F

def StressFree (W : Mat33 → EReal) : Prop :=
  (∀ F : Mat33, (0 : EReal) ≤ W F) ∧
  (∀ F : Mat33, W F = (0 : EReal) ↔ F ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)

def LinearDetControl (W : Mat33 → EReal) (c : ℝ) : Prop :=
  0 < c ∧ ∀ F : Mat33, 1 < |F.det - 1| → ((c * |F.det - 1| : ℝ) : EReal) ≤ W F

def KruzikRivaConjectureFor (W : Mat33 → EReal) (π : ℝ) : Prop :=
  ∃ c : ℝ, ∀ ξ : Mat32,
    quasiconvexEnvelope (reducedDensity (pressureDensity W π)) ξ =
      quasiconvexEnvelope (reducedDensity W) ξ + (c : EReal)

def KruzikRivaCellConjectureFor (W : Mat33 → EReal) (π : ℝ) : Prop :=
  ∃ c : ℝ, ∀ ξ : Mat32,
    quasiconvexCellEnvelope (reducedDensity (pressureDensity W π)) ξ =
      quasiconvexCellEnvelope (reducedDensity W) ξ + (c : EReal)

def KruzikRivaConjecture : Prop :=
  ∀ (W : Mat33 → EReal) (p c₁ c₂ π : ℝ),
    MembraneHypotheses W p c₁ c₂ →
    3 ≤ p →
    (p = 3 → -c₁ < π) →
    KruzikRivaConjectureFor W π

def KruzikRivaCellConjecture : Prop :=
  ∀ (W : Mat33 → EReal) (p c₁ c₂ π : ℝ),
    MembraneHypotheses W p c₁ c₂ →
    3 ≤ p →
    (p = 3 → -c₁ < π) →
    KruzikRivaCellConjectureFor W π

def membraneEnergyOfGrad (W : Mat33 → EReal) (π : ℝ) (S : Set (ℝ × ℝ))
    (G : ℝ × ℝ → Mat32) : EReal :=
  setIntegralEReal
    (fun x => quasiconvexEnvelope (reducedDensity (pressureDensity W π)) (G x)) S

def membraneEnergy (W : Mat33 → EReal) (π : ℝ) (S : Set (ℝ × ℝ))
    (y : ℝ × ℝ → Vec3) : EReal :=
  membraneEnergyOfGrad W π S (gradMatrix y)

def membraneCellEnergyOfGrad (W : Mat33 → EReal) (π : ℝ) (S : Set (ℝ × ℝ))
    (G : ℝ × ℝ → Mat32) : EReal :=
  setIntegralEReal
    (fun x => quasiconvexCellEnvelope (reducedDensity (pressureDensity W π)) (G x)) S

def membraneCellEnergy (W : Mat33 → EReal) (π : ℝ) (S : Set (ℝ × ℝ))
    (y : ℝ × ℝ → Vec3) : EReal :=
  membraneCellEnergyOfGrad W π S (gradMatrix y)

def IsGradMembraneMinimizer (W : Mat33 → EReal) (π : ℝ) (S : Set (ℝ × ℝ))
    (G₀ : ℝ × ℝ → Mat32) : Prop :=
  ∀ G : ℝ × ℝ → Mat32, membraneEnergyOfGrad W π S G₀ ≤ membraneEnergyOfGrad W π S G

def IsMembraneMinimizer (W : Mat33 → EReal) (π : ℝ) (S : Set (ℝ × ℝ))
    (y₀ : ℝ × ℝ → Vec3) : Prop :=
  ∀ y : ℝ × ℝ → Vec3, membraneEnergy W π S y₀ ≤ membraneEnergy W π S y

def IsGradMembraneCellMinimizer (W : Mat33 → EReal) (π : ℝ) (S : Set (ℝ × ℝ))
    (G₀ : ℝ × ℝ → Mat32) : Prop :=
  ∀ G : ℝ × ℝ → Mat32, membraneCellEnergyOfGrad W π S G₀ ≤ membraneCellEnergyOfGrad W π S G

def IsMembraneCellMinimizer (W : Mat33 → EReal) (π : ℝ) (S : Set (ℝ × ℝ))
    (y₀ : ℝ × ℝ → Vec3) : Prop :=
  ∀ y : ℝ × ℝ → Vec3, membraneCellEnergy W π S y₀ ≤ membraneCellEnergy W π S y

end MembranePressure
