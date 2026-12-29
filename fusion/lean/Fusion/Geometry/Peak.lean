module

public import Fusion.Geometry.CoilLine

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set MeasureTheory Real Transport

namespace CoilLine

variable (X : CoilLine) (S : Section) (k ξ u : ℝ)

def magnet : Magnet := Magnet.mk k S.M (X.normal S ξ) (X.tangent S ξ) u

end CoilLine

namespace Hardware

variable (D : Hardware) (S : Section) (X : CoilLine) (K V k ξ u : ℝ)

def sheltered (l : ℝ) : Prop :=
  let e := X.U + S.I + (D.P.w + D.P.b) + D.distortion K
  let e' := X.U + S.I + S.M * (D.P.w + D.P.b) + D.distortion K
  l + e ≤ X.baseX S ∧ X.baseX S + e + l ≤ D.P.R ∧
  l + e' ≤ X.baseY S ∧ X.baseY S + e' + l ≤ D.C.Q

def peakRange : Prop :=
  D.bendFits S K ∧ D.legFits S K V ∧ D.planeError S K V < D.planeDistance S ∧
    X.enclosed S ∧ D.P.b ≤ D.P.w ∧ ∃ l, 0 < l ∧ D.sheltered S X K l

def sourceFlow (a : ℝ) (ha : 0 < a) (c : Cell) (F : Flux c) : Prop :=
  (D.narrow a ha).bendMatch S (X.normal S ξ) (X.tangent S ξ) u c ∧
    F.curvedSteady k (D.coefficient S)

def resolved (h σ : ℝ) {c : Cell} (F : Flux c) (μ : Landing c) : Prop :=
  let B := X.magnet S k ξ u
  D.lands V B σ F μ ∧ ∀ᵐ z ∂(μ : Measure (Segment c.Q × ℝ)),
    |B.register D.C.D D.P.R σ z.2 - z.1.val| ≤ D.lowerSlope S K V * h / 2

def hasFlow : Prop :=
  ∀ a (ha : 0 < a), (∃ c F, D.sourceFlow S X k ξ u a ha c F) ∧
    ∀ c F, D.sourceFlow S X k ξ u a ha c F → ∀ σ, (σ = 1 ∨ σ = -1) → ∀ h, 0 < h →
      (∃ μ, D.resolved S X K V k ξ u h σ F μ) ∧
      (D.labelError V ≤ D.lowerSlope S K V * h / 2 →
        ∀ μ, D.lands V (X.magnet S k ξ u) σ F μ → D.resolved S X K V k ξ u h σ F μ)

def coolStrip (h J a : ℝ) (ha : 0 < a) : Prop :=
  ∀ c F, D.sourceFlow S X k ξ u a ha c F → ∀ σ, (σ = 1 ∨ σ = -1) →
    ∀ μ, D.resolved S X K V k ξ u h σ F μ → ∀ y, closedMass μ (y-h) (y+h) ≤ J * h

def hotSpot (h G a : ℝ) (ha : 0 < a) : Prop :=
  ∀ c F, D.sourceFlow S X k ξ u a ha c F →
    ∀ μ, D.resolved S X K V k ξ u h 1 F μ →
      ∃ y, |y| ≤ D.C.B ∧ G * √h ≤ openMass μ (y-h) (y+h)

def coolRate (v : ℝ) : ℝ :=
  if D.P.p = 0 then 1024 * D.P.R * D.upperSlope S K V / ((1 + S.M) * v * D.P.w)
  else 128 * D.P.R * D.upperSlope S K V / (S.M * D.P.b * D.P.w)

def hotRate (s v : ℝ) : ℝ :=
  let δ := min 1 ((1 + S.M) * v / (2 * D.P.w))
  (if D.P.p = 0 then s / 32 else s * (δ / (64 * (D.P.p + 1 : ℝ)))) *
    (√(D.P.R * D.lowerSlope S K V / 2) / D.P.w)

def panelReserve (s a₁ : ℝ) : Prop :=
  ∀ power H₃ wallArea : ℝ, 0 < power → 0 < H₃ → 0 < wallArea →
    ∃ B : Limits, B.power = power ∧ B.area = 2 * D.C.B * H₃ ∧ B.wallArea = wallArea ∧
      B.α = 1 - s / 2 ∧ B.γ = 1 - s / 2 ∧ B.capture = s / 2 ∧ B.redistribution = s / 8 ∧
      ∀ k ∈ Ioc 0 K, ∀ ξ u, |ξ| ≤ X.U → |u| ≤ S.I → ∀ a (ha : 0 < a), a ≤ a₁ →
        ∀ c F d, (D.narrow a ha).curveTrial S B k (X.normal S ξ) (X.tangent S ξ) u c F d →
          B.severity d ≤ -(s/8)

def upperStrips : Prop :=
  ∀ v, 0 ≤ v → (0 < v ∨ 0 < D.P.p) → 0 < D.coolRate S K V v ∧
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ k ∈ Ioc 0 K, ∀ ξ u, |ξ| ≤ X.U → |u| ≤ S.I →
      X.radius S D.P k + v ≤ |u - ξ - X.offset S D.P k| →
        ∀ h ∈ Ioc 0 h₀, ∀ a (ha : 0 < a), C * a ≤ h →
          D.coolStrip S X K V k ξ u h (D.coolRate S K V v) a ha

def lowerStrips (s : ℝ) : Prop :=
  ∀ v, 0 ≤ v → (0 < v ∨ D.P.p = 0) → 0 < D.hotRate S K V s v ∧
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ k ∈ Ioc 0 K, ∀ ξ u, |ξ| ≤ X.U → |u| ≤ S.I →
      |u - ξ - X.offset S D.P k| ≤ X.radius S D.P k - v →
        ∀ h ∈ Ioc 0 h₀, ∀ a (ha : 0 < a), C * a ≤ h →
          D.hotSpot S X K V k ξ u h (D.hotRate S K V s v) a ha

end Hardware

def PeakTarget : Prop :=
  ∀ (D : Hardware) (S : Section) (X : CoilLine) (K V : ℝ), D.peakRange S X K V →
    (∀ k ∈ Ioc 0 K, ∀ ξ u, |ξ| ≤ X.U → |u| ≤ S.I → D.hasFlow S X K V k ξ u) ∧
    ∃ s a₁ : ℝ, s ∈ Ioc 0 (1/4) ∧ 0 < a₁ ∧ D.panelReserve S X K s a₁ ∧
      D.upperStrips S X K V ∧ D.lowerStrips S X K V s

end Fusion.Geometry
