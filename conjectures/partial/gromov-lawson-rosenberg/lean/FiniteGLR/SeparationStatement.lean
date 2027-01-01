module

public import FiniteGLR.BipolarMetric
public import FiniteGLR.Cylinder
public import Mathlib.Analysis.SpecialFunctions.Arcosh

@[expose] public section

set_option autoImplicit false
noncomputable section

open Real MeasureTheory

namespace FiniteGLR.Collar.Bipolar

open scoped ContDiff

def zeroTrace (d T : ℝ) (v : ℝ → ℂ) : Prop :=
  (∫ θ in -π..π, (scale (focus d T) T θ) • v θ) = 0

def Periodic (v : Field) : Prop :=
  ContDiff ℝ 1 (Function.uncurry v) ∧ ∀ t, v t π = v t (-π)

def Projected (d T : ℝ) (v : Field) : Prop :=
  Periodic v ∧ zeroTrace d T (v T) ∧ zeroTrace d T (v (-T))

def ProjectionBound : Prop :=
  ∀ d T : ℝ, 0 < d → 0 < T → 2 ≤ cosh T →
    ∀ v : Field, Projected d T v → ∀ p : ℝ, p * volumeMass d T v ≤ robin p d T v

def Separation : Prop :=
  ∃ u : Field, Test u ∧ ∀ p : ℝ, 0 < p → ∃ δ : ℝ, 0 < δ ∧
    ∀ d : ℝ, 0 < d → d < δ → ∀ r : ℝ, 0 < r → r ≤ d / 2 →
      ∃ T : ℝ, 0 < T ∧ radius d T = r ∧
        Inside d T u ∧ 0 < volumeMass d T u ∧ robin p d T u < 0 ∧
        ∀ v : Field, Projected d T v → 0 < volumeMass d T v →
          p ≤ robin p d T v / volumeMass d T v

end FiniteGLR.Collar.Bipolar
end
