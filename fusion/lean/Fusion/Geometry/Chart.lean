module

public import Fusion.Geometry.Section
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real

def stable (m A Z u x y : ℝ) : ℝ := y - m * x + m * (A - u) - Z

def weight (g X Y : ℝ) : ℝ := g ^ 2 / (g ^ 2 + X ^ 2 + Y ^ 2)

def variation (g X Y : ℝ) : ℝ :=
  -2 * weight g X Y * (X ^ 2 - Y ^ 2) / (g ^ 2 + X ^ 2 + Y ^ 2)

def penalty (g R Q : ℝ) : ℝ := (R ^ 2 + Q ^ 2) / (g ^ 2 + R ^ 2 + Q ^ 2)

def peakVariation (g R Q : ℝ) : ℝ :=
  let z := min g (max R Q)
  2 * g ^ 2 * z ^ 2 / (g ^ 2 + z ^ 2) ^ 2

def sourceSpan (L T m d b w : ℝ) : ℝ :=
  |(1 - m ^ 2) * L + m * d| + (1 + m ^ 2) * T + |m| * (b + w)

def ChartTarget : Prop :=
  (∀ (m A Z u x y ℓ : ℝ), 0 < ℓ →
    let X := coordinate m A Z u x y
    let Y := stable m A Z u x y
    let g := layer ℓ m
    let U := normalField m A u x y
    let V := tangentField m Z x y
    U + m * V = X ∧ V - m * U = -Y ∧
    weight g X Y = ℓ ^ 2 / (ℓ ^ 2 + U ^ 2 + V ^ 2) ∧
    HasDerivAt (fun t => weight g (coordinate m A Z u (x+t*U) (y+t*V))
      (stable m A Z u (x+t*U) (y+t*V))) (variation g X Y) 0) ∧
  ∀ (S : Section) (m A Z u x b w : ℝ), S.state m A Z → |x| ≤ b + w →
    let d := residual (S.L + Z) m A u
    |coordinate m A Z u x S.L| ≤ |d| + b + w ∧
    |stable m A Z u x S.L| ≤ sourceSpan S.L S.T m d b w

def MetricTarget : Prop :=
  ∀ (g R Q : ℝ), 0 < g → 0 ≤ R → 0 ≤ Q →
    (0 ≤ penalty g R Q ∧ penalty g R Q < 1) ∧
    IsGreatest {d : ℝ | ∃ X Y, |X| ≤ R ∧ |Y| ≤ Q ∧ d = 1 - weight g X Y} (penalty g R Q) ∧
    IsGreatest {d : ℝ | ∃ X Y, |X| ≤ R ∧ |Y| ≤ Q ∧ d = |variation g X Y|}
      (peakVariation g R Q) ∧
    peakVariation g R Q ≤ 1 / 2 ∧
    peakVariation g R Q ≤ 2 * penalty g R Q

end Fusion.Geometry
