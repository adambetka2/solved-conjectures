module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace ClampedPlate

def openBox {d : ℕ} (a : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i => Set.Ioo (-(a i / 2)) (a i / 2)

def IsTestFun {d : ℕ} (Ω : Set (Fin d → ℝ)) (u : (Fin d → ℝ) → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω

def partialDeriv {d : ℕ} (i : Fin d) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ u x (Pi.single i 1)

def secondPartial {d : ℕ} (i j : Fin d) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  partialDeriv i (partialDeriv j u) x

def laplacian {d : ℕ} (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, secondPartial i i u x

def gradSq {d : ℕ} (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (partialDeriv i u x) ^ 2

def clampedPlateEigenvalue {d : ℕ} (a : Fin d → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ u : (Fin d → ℝ) → ℝ,
    IsTestFun (openBox a) u ∧
    (0 < ∫ x in openBox a, (u x) ^ 2) ∧
    r = (∫ x in openBox a, (laplacian u x) ^ 2) / (∫ x in openBox a, (u x) ^ 2) }

def clampedBucklingEigenvalue {d : ℕ} (a : Fin d → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ u : (Fin d → ℝ) → ℝ,
    IsTestFun (openBox a) u ∧
    (0 < ∫ x in openBox a, gradSq u x) ∧
    r = (∫ x in openBox a, (laplacian u x) ^ 2) / (∫ x in openBox a, gradSq u x) }

def clampedPlate2D (a b : ℝ) : ℝ :=
  clampedPlateEigenvalue ![a, b]

def clampedBuckling2D (a b : ℝ) : ℝ :=
  clampedBucklingEigenvalue ![a, b]

def clampedPlate3D (a b c : ℝ) : ℝ :=
  clampedPlateEigenvalue ![a, b, c]

def ClampedPlate2DIsochoricStability : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    clampedPlate2D (Real.sqrt (a * b)) (Real.sqrt (a * b)) +
      (7 / 2 : ℝ) * Real.pi ^ 4 * ((a ^ 4)⁻¹ + (b ^ 4)⁻¹ - 2 * ((a * b) ^ 2)⁻¹) ≤
      clampedPlate2D a b

def ClampedPlate2DIsochoric : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    clampedPlate2D (Real.sqrt (a * b)) (Real.sqrt (a * b)) ≤ clampedPlate2D a b ∧
    (clampedPlate2D a b = clampedPlate2D (Real.sqrt (a * b)) (Real.sqrt (a * b)) ↔ a = b)

def ClampedPlate2DIsoperimetric : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    clampedPlate2D ((a + b) / 2) ((a + b) / 2) ≤ clampedPlate2D a b ∧
    (clampedPlate2D a b = clampedPlate2D ((a + b) / 2) ((a + b) / 2) ↔ a = b)

def ClampedBuckling2DIsochoricStability : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    clampedBuckling2D (Real.sqrt (a * b)) (Real.sqrt (a * b)) +
      (1 / 12 : ℝ) * Real.pi ^ 2 * ((a ^ 2)⁻¹ + (b ^ 2)⁻¹ - 2 * (a * b)⁻¹) ≤
      clampedBuckling2D a b

def ClampedBuckling2DIsochoric : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    clampedBuckling2D (Real.sqrt (a * b)) (Real.sqrt (a * b)) ≤ clampedBuckling2D a b ∧
    (clampedBuckling2D a b = clampedBuckling2D (Real.sqrt (a * b)) (Real.sqrt (a * b)) ↔ a = b)

def ClampedBuckling2DIsoperimetric : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    clampedBuckling2D ((a + b) / 2) ((a + b) / 2) ≤ clampedBuckling2D a b ∧
    (clampedBuckling2D a b = clampedBuckling2D ((a + b) / 2) ((a + b) / 2) ↔ a = b)

def ClampedPlate3DIsochoricStability : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
    let g := (a * b * c) ^ ((1 : ℝ) / 3)
    clampedPlate3D g g g +
      (5 / 18 : ℝ) * Real.pi ^ 4 * ((a ^ 4)⁻¹ + (b ^ 4)⁻¹ + (c ^ 4)⁻¹ - 3 * (g ^ 4)⁻¹) ≤
      clampedPlate3D a b c

def ClampedPlate3DIsochoric : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
    let g := (a * b * c) ^ ((1 : ℝ) / 3)
    clampedPlate3D g g g ≤ clampedPlate3D a b c ∧
    (clampedPlate3D a b c = clampedPlate3D g g g ↔ a = b ∧ b = c)

def ClampedPlate3DIsoperimetric : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
    let s := Real.sqrt ((a * b + b * c + c * a) / 3)
    clampedPlate3D s s s ≤ clampedPlate3D a b c ∧
    (clampedPlate3D a b c = clampedPlate3D s s s ↔ a = b ∧ b = c)

end ClampedPlate
