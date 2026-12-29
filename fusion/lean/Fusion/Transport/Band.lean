module

public import Fusion.Transport.Island

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Geometry

variable {S : Cell}

def Flux.openBand (F : Flux S) (σ α β : ℝ) : ℝ :=
  (oriented F.plus F.minus σ : Measure (Segment S.Q)).real {y | α < y.val ∧ y.val < β}

def Flux.closedBand (F : Flux S) (σ α β : ℝ) : ℝ :=
  (oriented F.plus F.minus σ : Measure (Segment S.Q)).real {y | α ≤ y.val ∧ y.val ≤ β}

def Cell.bentBand (S : Cell) (k θ σ α β : ℝ) : ℝ :=
  bentInput S k fun x y =>
    if α ≤ σ*(x*y)/S.R ∧ σ*(x*y)/S.R ≤ β then curvedShare k θ S.R S.Q σ x y else 0

def BandTarget : Prop :=
  ∀ (R Q Θ ρ : ℝ), 0 < R → 0 < Q → 0 ≤ Θ → 0 < ρ → ρ ≤ R*Q →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : Cell) (F : Flux S) (k θ : ℝ), S.R = R → S.Q = Q →
        Island.admissible S k θ → θ ≤ Θ → F.curvedSteady k θ →
        ∀ σ, (σ = 1 ∨ σ = -1) → ∀ α β δ : ℝ, 0 < δ →
          let e := S.curvedLabels k ρ + S.curvedCorners k ρ + C*(1+Q/δ)^2*S.a^2
          S.bentBand k θ σ (α+δ) (β-δ) - e ≤ F.openBand σ α β ∧
          F.openBand σ α β ≤ F.closedBand σ α β ∧
          F.closedBand σ α β ≤ S.bentBand k θ σ (α-δ) (β+δ) + e

end Fusion.Transport
