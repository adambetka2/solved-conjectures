module

public import Fusion.Geometry.CurvedChoice

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set

def CurvedFamilyTarget : Prop :=
  ∀ (S : Section) (R ℓ δ η J H H₃ : ℝ) (p : ℕ), 0 < S.M → 0 < S.T →
    S.extreme S.M ≤ S.I → S.T + S.I + S.M * (S.F + S.M * S.T) < S.L →
    S.extreme S.M + S.I + S.M * S.T ≤ R → 0 < ℓ → 0 < p → δ ∈ Ico 0 R → 0 ≤ η →
    0 ≤ J → 0 ≤ H → 0 < spanPhase S.M J H → 0 < H₃ →
    ∀ power wallArea wallAverage capture : ℝ, 0 < power → 0 < wallArea → 0 < wallAverage →
    capture ∈ Ioo 0 1 →
    ∃ (D : Hardware) (B : Limits) (K V ζ ω τ a₁ : ℝ),
      D.P.R = R ∧ D.P.p = p ∧ D.ℓ = ℓ ∧ D.C.δ = δ ∧ D.C.η = η ∧
      D.bendFits S K ∧ D.legFits S K V ∧ D.planeError S K V < D.planeDistance S ∧
      B.power = power ∧ B.area = 2 * D.C.B * H₃ ∧ B.wallArea = wallArea ∧
      B.wallAverage = wallAverage ∧ B.capture = capture ∧ B.α = 3 / 4 ∧
      τ = min (1 / 4) (min B.γ (1 - capture)) / 16 ∧ B.redistribution = τ ∧ 0 < τ ∧
      D.P.b = S.M * S.T / 2 ∧ D.P.w = D.P.b * τ ^ p / 8 ∧ 0 < D.P.w ∧
      0 < ζ ∧ 0 < ω ∧ 0 < a₁ ∧ D.thermalTest S B K D.P.w τ (1 - 2*τ) (1 - 4*τ) τ τ ∧
      ∀ k ∈ Ioc 0 K, ∀ a (ha : 0 < a), a ≤ a₁ → ∀ X : Access, X.J = J → X.H = H → X.total ≤ ζ →
        let G := D.narrow a ha
        S.calibrated X k ∧ G.rotationDecision S B K V k X D.P.w τ τ ∧
        D.safeMotion S K D.P.w τ (S.turnedError X k) ∧
        G.curveValue S B k (S.tiltedPolicies X k) ≤ -τ ∧
        (ζ / 2 ≤ X.N → S.collision X k 0 S.T ∧ τ ≤ G.curveValue S B k (S.scanPolicies X k)) ∧
        (X.N ≤ ω * k ^ 2 → D.safeMotion S K D.P.w τ (S.threeError X k) ∧
          G.curveValue S B k (S.scanPolicies X k) ≤ -τ)

end Fusion.Geometry
