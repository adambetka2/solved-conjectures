module

public import Fusion.Geometry.Registration
public import Fusion.Geometry.Scan

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Transport

abbrev ActionSet := ℝ → ℝ → ℝ → Prop

namespace Section

variable (S : Section) (J : Access) (k : ℝ)

def tiltedAction (f : ℝ → ℝ) : ActionSet :=
  fun A Z u => ∃ e, |e| ≤ J.total ∧ u = f (S.rotated k A Z + e)

def scanAction (f : Scan → ℝ) : ActionSet :=
  fun A Z u => ∃ p, S.records J k p A Z ∧ u = f p

def tiltedPolicies : Set ActionSet :=
  {π | ∃ f, S.admissible f ∧ π = S.tiltedAction J k f}

def scanPolicies : Set ActionSet :=
  {π | ∃ f, S.admissible f ∧ π = S.scanAction J k f}

def constantPolicies : Set ActionSet :=
  {π | ∃ v, |v| ≤ S.I ∧ π = fun _ _ u => u = v}

def statePolicies : Set ActionSet :=
  {π | ∃ f : ℝ → ℝ → ℝ, (∀ A Z, |f A Z| ≤ S.I) ∧ π = fun A Z u => u = f A Z}

end Section

namespace Hardware

variable (D : Hardware) (S : Section) (B : Limits) (K V k : ℝ) (J : Access)

def guarantee (z : ℝ) (π : ActionSet) : Prop :=
  ∀ A Z u, S.state S.M A Z → π A Z u → ∀ c F d,
    D.curveTrial S B k A Z u c F d → B.severity d ≤ z

def curveCaps (X : Set ActionSet) : Set ℝ :=
  {z | ∃ π ∈ X, D.guarantee S B k z π}

def curveValue (X : Set ActionSet) : ℝ := sInf (D.curveCaps S B k X)

def orderedCaps (X : Set ActionSet) : Prop :=
  (D.curveCaps S B k X).Nonempty ∧ BddBelow (D.curveCaps S B k X) ∧
  D.curveValue S B k S.statePolicies ≤ D.curveValue S B k X ∧
  D.curveValue S B k X ≤ D.curveValue S B k S.constantPolicies

def safeMotion (x z E : ℝ) : Prop :=
  S.stroke E ∈ Icc 0 S.I ∧ x + D.distortion K + D.P.w + E < D.P.b * z ^ D.P.p

def farFloor (x s₀ s : ℝ) : Prop :=
  let U := D.bendHeight S + D.distortion K
  let q := curvature K D.P.R D.C.Q
  D.distortion K < D.bendFloor S ∧ U < D.C.Q ∧ 0 < x ∧ s₀ ∈ Ioc 0 1 ∧ s ∈ Ioc 0 1 ∧
  s₀ * (D.C.Q ^ 2 + D.P.R ^ 2 + 2 * D.ℓ ^ 2 * (1 + S.M ^ 2) * Real.log (D.P.R / x)) ≤
    D.C.Q ^ 2 - U ^ 2 ∧ s ≤ (1 - q) * s₀ / (1 - q * s₀)

def thermalTest (x z s₀ s τ e : ℝ) : Prop :=
  0 ≤ e ∧ 0 < τ ∧ z ∈ Ioo 0 1 ∧ D.farFloor S K x s₀ s ∧
  (1 + z) / 2 + e + B.redistribution ≤ B.α * (1 - τ) ∧
  1 - (1 - z) * s + e + B.redistribution ≤ min (B.γ * (1 - τ)) (1 - B.capture - τ) ∧
  D.P.b + D.P.w + D.distortion K + x ≤ S.M * S.T ∧
  B.α * (1 + τ) + e + B.redistribution ≤ s

def allCurved (τ A Z u : ℝ) : Prop :=
  ∀ c F d, D.curveTrial S B k A Z u c F d → τ ≤ B.severity d

def rotationDecision (x z τ : ℝ) : Prop :=
  (∀ A Z u, S.state S.M A Z → |u| ≤ S.I →
    (∃ c F d, D.curveTrial S B k A Z u c F d) ∧
    ∀ s, |s| = 1 → D.receives K V (Magnet.mk k S.M A Z u) s) ∧
  D.orderedCaps S B k S.statePolicies ∧ D.orderedCaps S B k S.constantPolicies ∧
  D.orderedCaps S B k (S.tiltedPolicies J k) ∧ D.orderedCaps S B k (S.scanPolicies J k) ∧
  (D.safeMotion S K x z (S.turnedError J k) →
    S.admissible (S.turnedCommand J k) ∧
    D.guarantee S B k (-τ) (S.tiltedAction J k (S.turnedCommand J k)) ∧
    D.curveValue S B k (S.tiltedPolicies J k) ≤ -τ) ∧
  (S.collision J k 0 S.T →
    (∃ p, S.records J k p 0 S.T ∧ S.records J k p 0 (-S.T) ∧
      ∀ u, |u| ≤ S.I → D.allCurved S B k τ 0 S.T u ∨ D.allCurved S B k τ 0 (-S.T) u) ∧
    τ ≤ D.curveValue S B k (S.scanPolicies J k)) ∧
  (0 < S.span J → D.safeMotion S K x z (S.threeError J k) →
    S.admissible (S.threeCommand J k) ∧
    D.guarantee S B k (-τ) (S.scanAction J k (S.threeCommand J k)) ∧
    D.curveValue S B k (S.scanPolicies J k) ≤ -τ)

def certify (e : ℝ) : Prop :=
  ∀ k ∈ Ioc 0 K, ∀ J : Access, S.calibrated J k → ∀ x z s₀ s τ,
    D.thermalTest S B K x z s₀ s τ e → D.rotationDecision S B K V k J x z τ

end Hardware

def CurvedChoiceTarget : Prop :=
  ∀ (D : Hardware) (S : Section) (B : Limits) (K V : ℝ), D.bendFits S K → D.legFits S K V →
    (∀ e, D.curveTracks S K e → D.certify S B K V e) ∧
    (∀ ρ h l, D.bendBand S ρ h l → D.certify S B K V (D.bendError S ρ h)) ∧
    ((0 < D.P.p ∨ 0 < D.P.w) → ∀ e : ℝ, 0 < e → ∃ a₁ : ℝ, 0 < a₁ ∧
      ∀ a (ha : 0 < a), a ≤ a₁ → (D.narrow a ha).certify S B K V e)

end Fusion.Geometry
