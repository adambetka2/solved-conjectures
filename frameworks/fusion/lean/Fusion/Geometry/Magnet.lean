module

public import Fusion.Geometry.Chart
public import Fusion.Transport.Island
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport CellTest Real

def adjoint (m : ℝ) : ℝ := (1 - m) / (1 + m ^ 2)

def gain (m : ℝ) : ℝ := (1 + m) / (1 + m ^ 2)

def phase (m A Z : ℝ) : ℝ := (1 + m) * A - (1 - m) * Z

def spanPhase (m x y : ℝ) : ℝ := (1 - m) * x + (1 + m) * y

def wave (k t : ℝ) : ℝ := sin (2 * k * t) / (2 * k)

def bow (k t : ℝ) : ℝ := (wave k t - t) / 2

structure Magnet where
  k : ℝ
  m : ℝ
  A : ℝ
  Z : ℝ
  u : ℝ

namespace Magnet

variable (B : Magnet)

def U (x y : ℝ) : ℝ :=
  normalField B.m B.A (adjoint B.m * B.u) x y +
    gain B.m * bow B.k (spanPhase B.m x y + phase B.m B.A B.Z)

def V (x y : ℝ) : ℝ :=
  tangentField B.m B.Z x y - gain B.m * B.u -
    adjoint B.m * bow B.k (spanPhase B.m x y + phase B.m B.A B.Z)

def X₀ (x y : ℝ) : ℝ := coordinate B.m B.A B.Z B.u x y

def Y₀ (x y : ℝ) : ℝ := stable B.m B.A B.Z 0 x y + B.u

def X (x y : ℝ) : ℝ := bentX B.k (B.X₀ x y) (B.Y₀ x y)

def Y (x y : ℝ) : ℝ := bentY B.k (B.X₀ x y) (B.Y₀ x y)

def h (x y : ℝ) : ℝ := cos (B.k * (B.X₀ x y + B.Y₀ x y))

def attenuation (ℓ x y : ℝ) : ℝ := ℓ ^ 2 / (ℓ ^ 2 + B.U x y ^ 2 + B.V x y ^ 2)

def push (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun t => f (x + t * B.U x y) (y + t * B.V x y)) 0

def lift (f : Test) (x y : ℝ) : ℝ := f (B.X x y, B.Y x y)

def transverse (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (1 + B.m ^ 2) / 2 *
    (deriv (deriv (fun t => f (x + t * adjoint B.m) (y + t * gain B.m))) 0 +
      deriv (deriv (fun t => f (x + t * gain B.m) (y - t * adjoint B.m))) 0)

def walk (ℓ a₀ : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  B.push (fun X Y => B.attenuation ℓ X Y * B.push f X Y) x y +
    a₀ ^ 2 * B.transverse f x y

end Magnet

def MagnetTarget : Prop :=
  ∀ (B : Magnet), 0 < B.k →
    adjoint B.m ^ 2 + gain B.m ^ 2 = 2 / (1 + B.m ^ 2) ∧
    adjoint B.m * gain B.m + gain B.m * (-adjoint B.m) = 0 ∧
    ∀ x y : ℝ,
      let B₀ := {B with u := 0}
      B.U x y = B₀.U x y - adjoint B.m * B.u ∧ B.V x y = B₀.V x y - gain B.m * B.u ∧
      (B.U x y - B₀.U x y) ^ 2 + (B.V x y - B₀.V x y) ^ 2 = 2 * B.u ^ 2 / (1 + B.m ^ 2) ∧
      deriv (fun r => B.U r y) x + deriv (B.V x) y = 0 ∧
      deriv (fun r => B.V r y) x - deriv (B.U x) y =
        1 - cos (2 * B.k * (spanPhase B.m x y + phase B.m B.A B.Z)) ∧
      B.X₀ x y + B.Y₀ x y = spanPhase B.m x y + phase B.m B.A B.Z ∧
      B.push B.X x y = B.h x y * B.X x y ∧ B.push B.Y x y = -B.h x y * B.Y x y ∧
      B.h x y ^ 2 = heightSq B.k (B.X x y) (B.Y x y) ∧
      (1 + B.m ^ 2) * (B.U x y ^ 2 + B.V x y ^ 2) = normSq B.k (B.X x y) (B.Y x y)

def PullbackTarget : Prop :=
  ∀ (B : Magnet), 0 < B.k → ∀ ℓ a₀ : ℝ, 0 < ℓ → 0 < a₀ →
    ∀ f : Test, ContDiff ℝ 2 f → ∀ x y : ℝ,
      B.walk ℓ a₀ (B.lift f) x y =
        Island.parallel B.k (1 / (ℓ ^ 2 * (1 + B.m ^ 2))) f (B.X x y) (B.Y x y) +
          layer a₀ B.m ^ 2 * Island.perpendicular B.k f (B.X x y) (B.Y x y)

end Fusion.Geometry
