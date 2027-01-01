module

public import Fusion.Transport.Boundary
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport

def bend (k x y : ℝ) : ℝ := (Real.sin (k * (x + y)) / k - (x + y)) / 2

def bentX (k x y : ℝ) : ℝ := x + bend k x y

def bentY (k x y : ℝ) : ℝ := y + bend k x y

def heightSq (k X Y : ℝ) : ℝ := 1 - k ^ 2 * (X + Y) ^ 2

def normSq (k X Y : ℝ) : ℝ := X ^ 2 + Y ^ 2 - k ^ 2 * (X + Y) ^ 4 / 2

def bentInput (c : Cell) (k : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  c.incident (fun x => f (bentX k x (c.sourceY x)) (bentY k x (c.sourceY x)))

def bendsInside (c : Cell) (k : ℝ) : Prop :=
  ∀ x, |x - c.d| ≤ c.w + c.b →
    |bentX k x (c.sourceY x)| ≤ c.R ∧ |bentY k x (c.sourceY x)| ≤ c.Q

end Fusion.Geometry
