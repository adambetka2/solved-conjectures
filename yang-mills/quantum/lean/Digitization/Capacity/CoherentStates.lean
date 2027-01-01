module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped InnerProductSpace
open Finset Module
namespace Digitization.Capacity

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {R ι : Type} [Fintype R] [Fintype ι]

abbrev Joint (H R : Type) := PiLp 2 (fun _ : R => H)

def act (K : H →ₗ[ℂ] H) (ψ : Joint H R) : Joint H R :=
  WithLp.toLp 2 fun j => K (ψ j)

def expect (A : H →ₗ[ℂ] H) (ψ : H) : ℝ := (⟪ψ, A ψ⟫_ℂ).re

def meanEnergy (A : H →ₗ[ℂ] H) (ψ : Joint H R) : ℝ :=
  ∑ j, expect A (ψ j)

def IsEffect (A : H →ₗ[ℂ] H) : Prop :=
  ∀ x, 0 ≤ expect A x ∧ expect A x ≤ ‖x‖ ^ 2

def Register (K : ι → H →ₗ[ℂ] H) (m : ℕ) : Prop :=
  (∀ x, ∑ i, ‖K i x‖ ^ 2 = ‖x‖ ^ 2) ∧
  ∀ i, finrank ℂ (LinearMap.range (K i)) ≤ m

def Accurate (A : H →ₗ[ℂ] H) (K : ι → H →ₗ[ℂ] H) (E ε : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] (ψ : Joint H R), ‖ψ‖ ^ 2 = 1 → meanEnergy A ψ ≤ E →
    ∀ F : Joint H R →ₗ[ℂ] Joint H R, IsEffect F →
      |expect F ψ - ∑ i, expect F (act (K i) ψ)| ≤ ε

def loss (p : ℝ) : ℝ := (p + Real.sqrt (4 * p - 3 * p ^ 2)) / 2

def threshold (ε : ℝ) : ℝ := (1 + ε - Real.sqrt (1 + 2 * ε - 3 * ε ^ 2)) / 2

def RegisterLower : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {ι : Type} [Fintype ι] {m D : ℕ}
    (A : H →ₗ[ℂ] H) (u : H) (v : Fin D → H) (K : ι → H →ₗ[ℂ] H)
    (E ε p : ℝ), ‖u‖ = 1 → A u = 0 → Orthonormal ℂ v → (∀ j, ⟪u, v j⟫_ℂ = 0) →
    0 < D → 0 < p → p < 1 → 0 ≤ ε → ε < loss p →
    p * (∑ j, expect A (v j)) ≤ D * E → Register K m → Accurate A K E ε →
    (D : ℝ) * ((loss p - ε) / (p + Real.sqrt (p * (1 - p)))) ^ 2 ≤ m

def RegisterUpper : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (A : H →ₗ[ℂ] H) (u : H) (L : Submodule ℂ H) (Λ p : ℝ),
    ‖u‖ = 1 → A u = 0 → u ∈ L → 0 < Λ → 0 ≤ p → p ≤ 1 →
    (∀ x, Λ * ‖x - L.starProjection x‖ ^ 2 ≤ expect A x) →
    ∃ (ι : Type) (_ : Fintype ι) (K : ι → H →ₗ[ℂ] H),
      Register K (finrank ℂ L) ∧ Accurate A K (p * Λ) (loss p)

end Digitization.Capacity
