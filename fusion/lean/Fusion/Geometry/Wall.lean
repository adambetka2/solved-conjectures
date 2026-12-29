module

public import Fusion.Geometry.Delivery

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport

def WallTarget : Prop :=
  ∀ (D : Hardware) (S : Section) (B : Limits) (σ h x₀ : ℝ) (f : ℝ → ℝ),
    D.box S → S.admissible f →
    (D.works S B σ h x₀ f → D.wallCheck S B escapeFloor σ h x₀ f) ∧
    (¬D.wallCheck S B escapeFloor σ h x₀ f →
      ∃ m A Z e : ℝ, S.state m A Z ∧ |e| ≤ σ ∧
        ∃ c K F d, D.outcome S B m A Z (f (Section.reading x₀ h m A e)) c K F d ∧ ¬B.safe d)

end Fusion.Geometry
