module

public import Fusion.Geometry.MovingPeak

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set

variable {Y : Type}

namespace Hardware

variable (D : Hardware) (S : Section) (X : CoilLine) (K V k ν I : ℝ) (O : Diagnostic Y)

def protectsMoving (π : Y → ℝ) (H h a : ℝ) (ha : 0 < a) (ζ : ℝ) : Prop :=
  (∀ y, |π y| ≤ I) ∧ ∀ ξ, |ξ| ≤ X.U → ∀ y, O.report ξ y →
    D.below S X K V k ξ (π y) ν h (H*h) a ha ζ

def permitted (A : ℝ → ℝ → ∀ a : ℝ, 0 < a → ℝ → Prop) : Prop :=
  ∃ H C h₀ : ℝ, 0 < H ∧ 0 < C ∧ 0 < h₀ ∧ ∀ h ∈ Ioc 0 h₀,
    ∀ a (ha : 0 < a) ζ, 0 ≤ ζ → C*(a+D.P.R*ζ) ≤ h → A H h a ha ζ

def movingChoice : Prop :=
  D.permitted fun H h a ha ζ => ∃ π, D.protectsMoving S X K V k ν I O π H h a ha ζ

def movingCommand : Prop :=
  D.permitted (D.protectsMoving S X K V k ν I O (O.command (X.offset S D.P k) I X.U))

def movingWitness : Prop :=
  ∃ G C h₀ : ℝ, 0 < G ∧ 0 < C ∧ 0 < h₀ ∧ ∃ y, ∀ u, |u| ≤ I →
    ∃ ξ, |ξ| ≤ X.U ∧ O.report ξ y ∧
      ∀ h ∈ Ioc 0 h₀, ∀ a (ha : 0 < a) ζ, 0 ≤ ζ → C*(a+D.P.R*ζ) ≤ h →
        D.above S X K V k ξ u ν h G a ha ζ

end Hardware

def MovingChoiceTarget : Prop :=
  ∀ (D : Hardware) (S : Section) (X : CoilLine) (K V : ℝ), D.peakRange S X K V →
    ∀ k ∈ Ioc 0 K, ∀ ν, 0 ≤ ν → ∀ {Y : Type} (O : Diagnostic Y), O.exactOn X.U →
      ∀ I ∈ Icc 0 S.I,
        (D.movingChoice S X K V k ν I O ↔ D.currentPass S X k I O) ∧
        (D.currentPass S X k I O → D.movingCommand S X K V k ν I O) ∧
        (¬D.currentPass S X k I O → D.movingWitness S X K V k ν I O)

end Fusion.Geometry
