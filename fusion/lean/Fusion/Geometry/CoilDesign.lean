module

public import Fusion.Geometry.Current

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set

def CoilLine.ranked (X : CoilLine) (S : Section) (P : Pulse) (k : ℝ) (J : Access) : Prop :=
  let f := Diagnostic.full.threshold X S P k
  let t := (Diagnostic.tilted X S J k).threshold X S P k
  let n := (Diagnostic.scanned X S J k).threshold X S P k
  let c := (Diagnostic.fixed X).threshold X S P k
  0 < f ∧ f < t ∧ t < n ∧ n < c ∧ c < S.I

def designWidths (m L U b w I : ℝ) : Prop :=
  0 < U ∧ 0 < b ∧ b ≤ w ∧ U + I + (w + b) < m * (shear m * L) ∧
  2 * (w + b) / (1 + m) + U < I

def installed (m L ℓ δ η : ℝ) (p : ℕ) (U b w I : ℝ) : Prop :=
  ∃ (D : Hardware) (S : Section) (X : CoilLine) (K V : ℝ),
    S.M = m ∧ S.L = L ∧ D.ℓ = ℓ ∧ D.C.δ = δ ∧ D.C.η = η ∧ D.P.p = p ∧
    X.U = U ∧ D.P.b = b ∧ D.P.w = w ∧ S.I = I ∧ X.A = 0 ∧ X.Z = axial m * L ∧
    X.baseX S = shear m * L ∧ X.baseY S = m * (shear m * L) ∧ D.peakRange S X K V ∧
    ∀ k ∈ Ioc 0 K, |X.offset S D.P k| < U / 2 ∧
      ∀ J : Access, J.total ∈ Ioc 0 (adjoint m * U / 2) → X.ranked S D.P k J

def CoilDesignTarget : Prop :=
  ∀ (m L ℓ δ η : ℝ) (p : ℕ), m ∈ Ioo 0 1 → 0 < L → 0 < ℓ → 0 ≤ δ → 0 ≤ η →
    (∀ U b w I, designWidths m L U b w I → installed m L ℓ δ η p U b w I) ∧
    ∃ U b w I, designWidths m L U b w I ∧ installed m L ℓ δ η p U b w I

end Fusion.Geometry
