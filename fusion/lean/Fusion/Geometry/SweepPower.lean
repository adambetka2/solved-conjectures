module

public import Fusion.Geometry.MovingChoice
public import Fusion.Geometry.CurrentSteps

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Diagnostic

variable {Y : Type}

namespace Hardware

variable (D : Hardware) (S : Section) (X : CoilLine) (K V k ν I J d : ℝ) (O : Diagnostic Y)

def clears (b : ℝ) : Prop :=
  X.radius S D.P k < b ∨ 0 < D.P.p ∧ X.radius S D.P k ≤ b

def sampledPass : Prop :=
  D.clears S X k (O.clearance X.U (X.offset S D.P k) I J)

def sampledSafe (H h a : ℝ) (ha : 0 < a) (ζ : ℝ) (N : ℕ) (y : ℕ → Y) (u : ℕ → ℝ) : Prop :=
  steps I J N u ∧ ∀ x, O.compatible X.U d N y x → ∀ i ≤ N,
    D.below S X K V k (x i) (u i) ν h (H*h) a ha ζ

def sampledChoice : Prop :=
  D.permitted fun H h a ha ζ => ∀ N y, ∃ u,
    D.sampledSafe S X K V k ν I J d O H h a ha ζ N y u

def sampledCommand : Prop :=
  D.permitted fun H h a ha ζ => ∀ N y,
    D.sampledSafe S X K V k ν I J d O H h a ha ζ N y
      (O.sampled X.U (X.offset S D.P k) I J ∘ y)

def sampledWitness : Prop :=
  ∃ G C h₀ : ℝ, 0 < G ∧ 0 < C ∧ 0 < h₀ ∧ ∀ h ∈ Ioc 0 h₀,
    ∃ N y q, O.ramp X.U d N y q ∧ ∀ u, steps I J N u →
      ∃ z, |z| ≤ min O.error X.U ∧ ∃ i ≤ N,
        ∀ a (ha : 0 < a) ζ, 0 ≤ ζ → C*(a+D.P.R*ζ) ≤ h →
          D.above S X K V k (shift q z i) (u i) ν h G a ha ζ

def sweepPass : Prop := D.clears S X k (I-X.U+|X.offset S D.P k|)

def waveform (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc (-X.U) X.U) ∧ ∀ ξ, |ξ| ≤ X.U → |u ξ| ≤ I

def sweepSafe (H h a : ℝ) (ha : 0 < a) (ζ : ℝ) (u : ℝ → ℝ) : Prop :=
  waveform X I u ∧ ∀ ξ, |ξ| ≤ X.U →
    D.below S X K V k ξ (u ξ) ν h (H*h) a ha ζ

def sweepChoice : Prop :=
  D.permitted fun H h a ha ζ => ∃ u, D.sweepSafe S X K V k ν I H h a ha ζ u

def sweepCommand : Prop :=
  D.permitted fun H h a ha ζ => D.sweepSafe S X K V k ν I H h a ha ζ
    (fun _ => Diagnostic.reverse I (X.offset S D.P k))

def sweepWitness : Prop :=
  ∃ G C h₀ : ℝ, 0 < G ∧ 0 < C ∧ 0 < h₀ ∧ ∀ u, waveform X I u →
    ∃ ξ, |ξ| ≤ X.U ∧ ∀ h ∈ Ioc 0 h₀,
      ∀ a (ha : 0 < a) ζ, 0 ≤ ζ → C*(a+D.P.R*ζ) ≤ h →
        D.above S X K V k ξ (u ξ) ν h G a ha ζ

end Hardware

def SampledPowerTarget : Prop :=
  ∀ (D : Hardware) (S : Section) (X : CoilLine) (K V : ℝ), D.peakRange S X K V →
    ∀ k ∈ Ioc 0 K, ∀ ν, 0 ≤ ν → ∀ {Y : Type} (O : Diagnostic Y), O.exactOn X.U →
      ∀ I ∈ Icc 0 S.I, ∀ J d, 0 ≤ J → 0 < d →
        (D.sampledChoice S X K V k ν I J d O ↔ D.sampledPass S X k I J O) ∧
        (D.sampledPass S X k I J O → D.sampledCommand S X K V k ν I J d O) ∧
        (¬D.sampledPass S X k I J O → D.sampledWitness S X K V k ν I J d O)

def SweepPowerTarget : Prop :=
  ∀ (D : Hardware) (S : Section) (X : CoilLine) (K V : ℝ), D.peakRange S X K V →
    ∀ k ∈ Ioc 0 K, ∀ ν, 0 ≤ ν → ∀ I ∈ Icc 0 S.I,
      (D.sweepChoice S X K V k ν I ↔ D.sweepPass S X k I) ∧
      (D.sweepPass S X k I → D.sweepCommand S X K V k ν I) ∧
      (¬D.sweepPass S X k I → D.sweepWitness S X K V k ν I)

end Fusion.Geometry
