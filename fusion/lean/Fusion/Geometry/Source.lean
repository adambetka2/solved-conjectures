module

public import Fusion.Geometry.Delivery
public import Fusion.Transport.Label

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Transport

def labelWidth (c : Cell) (h k : ℝ) : Prop :=
  2 * k ≤ c.w * h ∨ 0 < c.p ∧ 2 * k ≤ c.b * h ^ c.p

def LabelTarget : Prop :=
  ∀ (c : Cell) (ρ h : ℝ), 0 < ρ → h ∈ Ioc 0 1 →
    (∀ k : ℝ, 0 < k → labelWidth c h k →
      (2 * ρ ≤ (|c.c| - |c.m| * (c.w + c.b)) * k → c.labelMass ρ ≤ h) ∧
      (2 * ρ ≤ |c.m| * k ^ 2 → c.labelMass ρ ≤ 2 * h)) ∧
    ((|c.d| + c.b * h ^ c.p + c.w) *
      (|c.c| + |c.m| * (c.b * h ^ c.p + c.w)) ≤ ρ → h ≤ c.labelMass ρ) ∧
    (c.d = 0 → c.b + c.w * h ≤ c.w →
      (c.w * h) * (|c.c| + |c.m| * (c.w * h)) ≤ ρ → h / 2 ≤ c.labelMass ρ)

def SourceTarget : Prop :=
  ∀ (D : Hardware) (S : Section), D.box S →
    (S.T < S.L → ∀ (m A Z u : ℝ) (c : Cell), S.state m A Z → |u| ≤ S.I →
      D.matchesCell S m A Z u c → ∀ ρ h k : ℝ, 0 < ρ → h ∈ Ioc 0 1 →
      0 < k → labelWidth c h k →
      4 * (S.F + S.I + c.w + c.b) * ρ ≤ (S.L - S.T) * k ^ 2 → c.labelMass ρ ≤ 2 * h) ∧
    (S.L ≤ S.T → ∃ m A Z u c, S.state m A Z ∧ |u| ≤ S.I ∧
      D.matchesCell S m A Z u c ∧ ∀ ρ : ℝ, 0 < ρ → c.labelMass ρ = 1) ∧
    ∀ m : ℝ, |m| ≤ S.M →
      ((∃ A Z u c, S.state m A Z ∧ |u| ≤ S.I ∧ D.matchesCell S m A Z u c ∧
        c.d = 0 ∧ c.c = 0) ↔ |S.L * axial m| ≤ S.T ∧ |S.L * shear m| ≤ S.F + S.I)

end Fusion.Geometry
