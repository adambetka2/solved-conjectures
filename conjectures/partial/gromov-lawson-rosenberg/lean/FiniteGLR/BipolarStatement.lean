module

public import FiniteGLR.Angular
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

set_option autoImplicit false
noncomputable section

open Real MeasureTheory

namespace FiniteGLR.Collar.Bipolar

open scoped ContDiff

def denom (t θ : ℝ) : ℝ := cosh t - cos θ

def focus (d T : ℝ) : ℝ := d * tanh T

def radius (d T : ℝ) : ℝ := d / cosh T

def scale (a t θ : ℝ) : ℝ := a / denom t θ

def location (a t θ : ℝ) : ℂ :=
  (↑(scale a t θ * sinh t) : ℂ) - ↑(scale a t θ * sin θ) * Complex.I

abbrev Profile := ℝ → ℝ → ℝ

def box (T : ℝ) (f : Profile) : ℝ :=
  ∫ θ in -π..π, ∫ t in -T..T, f t θ

def volumeMass (d T : ℝ) (u : Field) : ℝ :=
  box T fun t θ => scale (focus d T) t θ ^ 2 * ‖u t θ‖ ^ 2

def boundaryMass (d T : ℝ) (u : Field) : ℝ := ∫ θ in -π..π,
  scale (focus d T) T θ * (‖u T θ‖ ^ 2 + ‖u (-T) θ‖ ^ 2)

def robin (p d T : ℝ) (u : Field) : ℝ :=
  4 * (box T fun t θ => ‖radial u t θ‖ ^ 2 + ‖angular u t θ‖ ^ 2)
  + p * volumeMass d T u - 2 / radius d T * boundaryMass d T u

structure Test (u : Field) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry u)
  seam : ∀ t, u t π = -u t (-π)
  seamDeriv : ∀ t, angular u t π = -angular u t (-π)
  infinity : ∃ ε : ℝ, 0 < ε ∧ ∀ t θ, |t| < ε → |θ| < ε → u t θ = 0

def Inside (d T : ℝ) (u : Field) : Prop :=
  ∀ t ∈ Set.Icc (-T) T, ∀ θ ∈ Set.Icc (-π) π,
    1 ≤ ‖location (focus d T) t θ‖ → u t θ = 0

def PairEscape : Prop :=
  ∃ u : Field, Test u ∧ ∀ p : ℝ, 0 < p → ∃ δ : ℝ, 0 < δ ∧
    ∀ d : ℝ, 0 < d → d < δ → ∀ T : ℝ, 1 ≤ T →
      Inside d T u ∧ 0 < volumeMass d T u ∧ robin p d T u < 0

def DiskExterior (d T : ℝ) : Set ℂ :=
  {z | radius d T ≤ ‖z - d‖ ∧ radius d T ≤ ‖z + d‖}

def Coordinates : Prop :=
  ∀ (d T : ℝ), 0 < d → 0 < T →
    Set.BijOn (Function.uncurry (location (focus d T)))
      ((Set.Icc (-T) T ×ˢ Set.Ioc (-π) π) \ {(0,0)}) (DiskExterior d T)

end FiniteGLR.Collar.Bipolar
end
