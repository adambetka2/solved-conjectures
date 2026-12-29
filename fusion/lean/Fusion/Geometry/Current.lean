module

public import Fusion.Geometry.Peak

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set

variable {Y : Type}

def Diagnostic.threshold (O : Diagnostic Y) (X : CoilLine) (S : Section) (P : Pulse) (k : ℝ) : ℝ :=
  X.radius S P k + O.ambiguity (X.offset S P k) X.U

namespace Hardware

variable (D : Hardware) (S : Section) (X : CoilLine) (K V k I : ℝ) (O : Diagnostic Y)

def protects (π : Y → ℝ) (J h a : ℝ) (ha : 0 < a) : Prop :=
  (∀ y, |π y| ≤ I) ∧ ∀ ξ, |ξ| ≤ X.U → ∀ y, O.report ξ y →
    D.coolStrip S X K V k ξ (π y) h J a ha

def boundedPeak : Prop :=
  ∃ J C h₀ : ℝ, 0 < J ∧ 0 < C ∧ 0 < h₀ ∧ ∀ h ∈ Ioc 0 h₀, ∀ a (ha : 0 < a), C * a ≤ h →
    ∃ π, D.protects S X K V k I O π J h a ha

def automaticPeak : Prop :=
  ∃ J C h₀ : ℝ, 0 < J ∧ 0 < C ∧ 0 < h₀ ∧ ∀ h ∈ Ioc 0 h₀, ∀ a (ha : 0 < a), C * a ≤ h →
    D.protects S X K V k I O (O.command (X.offset S D.P k) I X.U) J h a ha

def adversePeak : Prop :=
  ∃ G C h₀ : ℝ, 0 < G ∧ 0 < C ∧ 0 < h₀ ∧ ∃ y, ∀ u, |u| ≤ I →
    ∃ ξ, |ξ| ≤ X.U ∧ O.report ξ y ∧
      ∀ h ∈ Ioc 0 h₀, ∀ a (ha : 0 < a), C * a ≤ h → D.hotSpot S X K V k ξ u h G a ha

def currentPass : Prop :=
  let j := O.threshold X S D.P k
  j < I ∨ 0 < D.P.p ∧ j ≤ I

end Hardware

def CurrentTarget : Prop :=
  ∀ (D : Hardware) (S : Section) (X : CoilLine) (K V : ℝ), D.peakRange S X K V →
    ∀ k ∈ Ioc 0 K, ∀ {Y : Type} (O : Diagnostic Y), O.exactOn X.U → ∀ I ∈ Icc 0 S.I,
      (D.boundedPeak S X K V k I O ↔ D.currentPass S X k I O) ∧
      (D.currentPass S X k I O → D.automaticPeak S X K V k I O) ∧
      (¬D.currentPass S X k I O → D.adversePeak S X K V k I O)

end Fusion.Geometry
