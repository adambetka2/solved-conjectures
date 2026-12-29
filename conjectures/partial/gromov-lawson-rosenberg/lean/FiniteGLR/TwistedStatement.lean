module

public import FiniteGLR.CollarEnergy
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

set_option autoImplicit false
noncomputable section

open Real MeasureTheory

namespace FiniteGLR.Collar

def turn : ℝ := 2 * π

def wave (q θ : ℝ) : ℂ := Complex.exp (↑(q * θ) * Complex.I)

def gap (q : ℝ) : ℝ := |q - ↑(round q)|

abbrev Field := ℝ → ℝ → ℂ

def radial (u : Field) (t θ : ℝ) : ℂ := deriv (fun s => u s θ) t

def angular (u : Field) (t θ : ℝ) : ℂ := deriv (u t) θ

structure Section (z : ℂ) (u : Field) : Prop where
  continuous : Continuous (Function.uncurry u)
  radialC : Continuous (Function.uncurry (radial u))
  angularC : Continuous (Function.uncurry (angular u))
  ray : ∀ θ, ContDiff ℝ 1 (fun t => u t θ)
  ring : ∀ t, ContDiff ℝ 1 (u t)
  twist : ∀ t, u t turn = z * u t 0

def mass (f : ℝ → ℂ) : ℝ := ∫ θ in (0 : ℝ)..turn, ‖f θ‖ ^ 2

def normal (L : ℝ) (u : Field) : ℝ :=
  4 * ∫ t in (0 : ℝ)..L, ∫ θ in (0 : ℝ)..turn, ‖radial u t θ‖ ^ 2 + ‖angular u t θ‖ ^ 2

def cylinderValues (z : ℂ) (L a : ℝ) (outerZero removeMean : Bool) : Set ℝ :=
  {v | ∃ u : Field, Section z u ∧ mass (u 0) = turn ∧ (outerZero → ∀ θ, u L θ = 0) ∧
    (removeMean → (∫ θ in (0 : ℝ)..turn, u 0 θ) = 0) ∧ v = normal L u - a * mass (u 0)}

def cost (k L : ℝ) (outerZero : Bool) : ℝ :=
  if outerZero then dirichletCost k L else freeCost k L

def CylinderCosts : Prop :=
  ∀ (q L a : ℝ) (b : Bool), 0 < L →
    IsLeast (cylinderValues (wave q turn) L a b false) ((cost (gap q) L b - a) * turn)

def ProjectedCosts : Prop :=
  ∀ (L a : ℝ) (b : Bool), 0 < L →
    IsLeast (cylinderValues 1 L a b true) ((cost 1 L b - a) * turn)

def Negative (z : ℂ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∃ v ∈ cylinderValues z L 2 true false, v < 0

def TwistCriterion : Prop := ∀ z : ℂ, ‖z‖ = 1 → (Negative z ↔ z ≠ -1)

end FiniteGLR.Collar
end
