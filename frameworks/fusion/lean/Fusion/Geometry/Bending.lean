module

public import Fusion.Geometry.FixedCost
public import Fusion.Geometry.Magnet
public import Fusion.Transport.CurvedCost

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set

namespace Hardware

variable (D : Hardware) (S : Section) (K : ℝ)

def distortion : ℝ := K ^ 2 * (D.P.R + D.C.Q) ^ 3 / 12

def sourceEnd : ℝ := S.extreme S.M + S.I + D.P.w + D.P.b

def bendHeight : ℝ := S.L + S.T + S.I + S.M * (S.F + D.P.w + D.P.b)

def bendFloor : ℝ := S.L - S.T - S.I - S.M * (S.F + D.P.w + D.P.b)

def bendFits : Prop :=
  0 < S.M ∧ 0 < K ∧ K * (D.P.R + D.C.Q) ≤ 1 / 2 ∧
  D.sourceEnd S + D.distortion K ≤ D.P.R ∧ D.bendHeight S + D.distortion K ≤ D.C.Q

def bendMatch (A Z u : ℝ) (c : Cell) : Prop :=
  c.a = layer D.P.a₀ S.M ∧ c.R = D.P.R ∧ c.Q = D.C.Q ∧ c.p = D.P.p ∧
    c.b = D.P.b ∧ c.w = D.P.w ∧ c.d = S.demand S.M A Z - u ∧
    c.c = S.L + S.M * A - Z + u ∧ c.m = S.M

def coefficient : ℝ := 1 / (D.ℓ ^ 2 * (1 + S.M ^ 2))

def curveTrial (B : Limits) (k A Z u : ℝ) (c : Cell) (F : Flux c) (d : Delivery) : Prop :=
  D.bendMatch S A Z u c ∧ F.curvedSteady k (D.coefficient S) ∧
    B.route (load F.plus) (load F.minus) F.escape d

def bendBand (ρ h l : ℝ) : Prop :=
  ρ ∈ Ioc 0 (D.P.R * D.C.Q) ∧ h ∈ Ioc 0 1 ∧ 0 < l ∧
  (2 * l ≤ D.P.w * h ∨ 0 < D.P.p ∧ 2 * l ≤ D.P.b * h ^ D.P.p) ∧
    64 * ρ ≤ S.M * l ^ 2 ∧ 16 * ρ ≤ D.C.Q * l

def bendError (ρ h : ℝ) : ℝ :=
  4 * h + 2 * Island.charge D.P.R D.C.Q (D.coefficient S) ρ * layer D.P.a₀ S.M ^ 2

def curveTracks (e : ℝ) : Prop :=
  ∀ k ∈ Ioc 0 K, ∀ A Z u : ℝ, S.state S.M A Z → |u| ≤ S.I → ∀ c, D.bendMatch S A Z u c →
    ∀ F : Flux c, F.curvedSteady k (D.coefficient S) → ∀ σ, branch σ →
      |F.observed σ - c.curvedReference k (D.coefficient S) σ| ≤ e

end Hardware

def BendingTarget : Prop :=
  (∀ (c : Cell) (k ρ h l : ℝ), 0 < c.m → c.m < 1 → 0 < k → k * (c.R + c.Q) ≤ 1 / 2 →
    bendsInside c k → 0 < ρ → h ∈ Ioc 0 1 → 0 < l → labelWidth c h l →
      (64 * ρ ≤ c.m * l ^ 2 → c.curvedLabels k ρ ≤ 2 * h) ∧
      (16 * ρ ≤ c.Q * l → c.curvedCorners k ρ ≤ 2 * h)) ∧
  ∀ (D : Hardware) (S : Section) (K : ℝ), D.bendFits S K →
    (∀ k ∈ Ioc 0 K, ∀ A Z u : ℝ, S.state S.M A Z → |u| ≤ S.I →
      (∀ B : Limits, ∃ c F d, D.curveTrial S B k A Z u c F d) ∧
      ∀ c, D.bendMatch S A Z u c → Island.admissible c k (D.coefficient S) ∧
        ∀ ξ : ℝ, |ξ| ≤ c.w + c.b →
          let B := Magnet.mk k S.M A Z u
          B.X₀ ξ S.L = c.d + ξ ∧ B.Y₀ ξ S.L = c.sourceY (c.d + ξ) ∧
          0 < B.h ξ S.L ∧ |bend k (B.X₀ ξ S.L) (B.Y₀ ξ S.L)| ≤ D.distortion K) ∧
    (∀ ρ h l, D.bendBand S ρ h l → D.curveTracks S K (D.bendError S ρ h)) ∧
    ((0 < D.P.p ∨ 0 < D.P.w) → ∀ e : ℝ, 0 < e → ∃ a₁ : ℝ, 0 < a₁ ∧
      ∀ a (ha : 0 < a), a ≤ a₁ → (D.narrow a ha).curveTracks S K e)

end Fusion.Geometry
