module

public import Fusion.Geometry.Current
public import Fusion.Transport.Shear

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set MeasureTheory Real Transport Island

namespace Hardware

variable (D : Hardware) (S : Section) (X : CoilLine) (K V k ξ u ν : ℝ)

def driven (a : ℝ) (ha : 0 < a) (ζ : ℝ) (c : Cell) (F : Flux c) : Prop :=
  (D.narrow a ha).bendMatch S (X.normal S ξ) (X.tangent S ξ) u c ∧
  ∃ v, limited v ν ∧ transverse v ζ ∧ F.movingSteady k (D.coefficient S) v

def operating : Prop :=
  ∀ a (ha : 0 < a) ζ, 0 ≤ ζ →
    (∃ c F, D.driven S X k ξ u ν a ha ζ c F ∧ F.movingSteady k (D.coefficient S) 0) ∧
    (∀ c, (D.narrow a ha).bendMatch S (X.normal S ξ) (X.tangent S ξ) u c →
      ∀ v, limited v ν → transverse v ζ → Continuous v →
        ∃ F : Flux c, F.movingSteady k (D.coefficient S) v) ∧
    ∀ c F, D.driven S X k ξ u ν a ha ζ c F → F.total = 1 ∧
      ∀ σ, (σ = 1 ∨ σ = -1) → ∀ h, 0 < h →
        (∃ μ, D.resolved S X K V k ξ u h σ F μ) ∧
        (D.labelError V ≤ D.lowerSlope S K V * h / 2 →
          ∀ μ, D.lands V (X.magnet S k ξ u) σ F μ → D.resolved S X K V k ξ u h σ F μ)

def below (h W a : ℝ) (ha : 0 < a) (ζ : ℝ) : Prop :=
  ∀ c F, D.driven S X k ξ u ν a ha ζ c F → ∀ σ, (σ = 1 ∨ σ = -1) →
    ∀ μ, D.resolved S X K V k ξ u h σ F μ → ∀ y, closedMass μ (y-h) (y+h) ≤ W

def above (h G a : ℝ) (ha : 0 < a) (ζ : ℝ) : Prop :=
  ∀ c F, D.driven S X k ξ u ν a ha ζ c F →
    ∀ μ, D.resolved S X K V k ξ u h 1 F μ →
      ∃ y, |y| ≤ D.C.B ∧ G * √h ≤ openMass μ (y-h) (y+h)

def press (s a₁ : ℝ) : Prop :=
  ∀ power H₃ wallArea : ℝ, 0 < power → 0 < H₃ → 0 < wallArea →
    ∃ B : Limits, B.power = power ∧ B.area = 2 * D.C.B * H₃ ∧ B.wallArea = wallArea ∧
      B.α = 1 - s / 2 ∧ B.γ = 1 - s / 2 ∧ B.capture = s / 2 ∧ B.redistribution = s / 8 ∧
      ∀ k ∈ Ioc 0 K, ∀ ξ u, |ξ| ≤ X.U → |u| ≤ S.I →
        ∀ a (ha : 0 < a) ζ, 0 ≤ ζ → a + D.P.R * ζ ≤ a₁ →
          ∀ c F, D.driven S X k ξ u ν a ha ζ c F →
            ∀ d, B.route (load F.plus) (load F.minus) F.escape d → B.severity d ≤ -(s/8)

def rim (h : ℝ) : ℝ :=
  if D.P.p = 0 then √(D.P.R * D.lowerSlope S K V * h / 2)/(2*(1+S.M)) else 0

def ceilingRate : ℝ :=
  256 * √(2 * D.P.R * D.upperSlope S K V) / (S.M * D.P.w)

def movingUpper : Prop :=
  ∀ v, 0 ≤ v → (0 < v ∨ 0 < D.P.p) → 0 < D.coolRate S K V v ∧
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ k ∈ Ioc 0 K, ∀ ξ u, |ξ| ≤ X.U → |u| ≤ S.I →
      X.radius S D.P k + v ≤ |u-ξ-X.offset S D.P k| →
        ∀ h ∈ Ioc 0 h₀, ∀ a (ha : 0 < a) ζ, 0 ≤ ζ → C*(a+D.P.R*ζ) ≤ h →
          D.below S X K V k ξ u ν h (D.coolRate S K V v * h) a ha ζ

def movingLower (s : ℝ) : Prop :=
  ∀ v, 0 ≤ v → (0 < v ∨ D.P.p = 0) → 0 < D.hotRate S K V s v ∧
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ k ∈ Ioc 0 K, ∀ ξ u, |ξ| ≤ X.U → |u| ≤ S.I →
      ∀ h ∈ Ioc 0 h₀, |u-ξ-X.offset S D.P k| ≤ X.radius S D.P k-v+D.rim S K V h →
        ∀ a (ha : 0 < a) ζ, 0 ≤ ζ → C*(a+D.P.R*ζ) ≤ h →
          D.above S X K V k ξ u ν h (D.hotRate S K V s v) a ha ζ

def movingCeiling : Prop :=
  0 < D.ceilingRate S K V ∧
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ k ∈ Ioc 0 K, ∀ ξ u, |ξ| ≤ X.U → |u| ≤ S.I →
      ∀ h ∈ Ioc 0 h₀, ∀ a (ha : 0 < a) ζ, 0 ≤ ζ → C*(a+D.P.R*ζ) ≤ h →
        D.below S X K V k ξ u ν h (D.ceilingRate S K V * √h) a ha ζ

end Hardware

def MovingPeakTarget : Prop :=
  ∀ (D : Hardware) (S : Section) (X : CoilLine) (K V : ℝ), D.peakRange S X K V →
    ∀ ν, 0 ≤ ν →
    (∀ k ∈ Ioc 0 K, ∀ ξ u, |ξ| ≤ X.U → |u| ≤ S.I → D.operating S X K V k ξ u ν) ∧
    ∃ s a₁ : ℝ, s ∈ Ioc 0 (1/4) ∧ 0 < a₁ ∧ D.press S X K ν s a₁ ∧
      D.movingUpper S X K V ν ∧ D.movingLower S X K V ν s ∧ D.movingCeiling S X K V ν

end Fusion.Geometry
