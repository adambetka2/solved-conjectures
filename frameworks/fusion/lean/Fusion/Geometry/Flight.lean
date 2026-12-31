module

public import Fusion.Transport.SwirlFlow
public import Fusion.Transport.ShearKernel

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open CellTest MeasureTheory

structure FlightBox where
  R : ℝ
  Q : ℝ
  Θ : ℝ
  Ω : ℝ
  K : ℝ
  l : ℝ
  span : 0 < R
  depth : 0 < Q
  guide : 0 ≤ Θ
  drive : 0 ≤ Ω
  layer : 0 < K
  pad : 0 < l

abbrev PathProfile := (ℝ × ℝ) → Test

namespace FlightBox

variable (B : FlightBox)

def contains (c : Cell) (k θ : ℝ) : Prop :=
  c.R = B.R ∧ c.Q = B.Q ∧ c.a ≤ B.K ∧ Island.admissible c k θ ∧ θ ≤ B.Θ ∧ c.insidePad k B.l

def bounded (P : PathProfile) (L : ℝ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry P) ∧ 0 ≤ L ∧
  ∀ k θ x y, 0 ≤ k → k*(B.R+B.Q) ≤ 1/2 → 0 ≤ θ → θ ≤ B.Θ → |x| ≤ B.R → |y| ≤ B.Q →
    |P (k,θ) (x,y)| ≤ L*(x^2+y^2)

end FlightBox

namespace Flight

variable {c : Cell}

def path (R : ℝ) (u : Test) (x y : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..(log R-log |x|), u (x*exp t,y*exp (-t))

def action (c : Cell) (k : ℝ) (u : Test) : ℝ := bentInput c k (path c.R u)

def bulk (F : Flux c) (k θ : ℝ) (u : Test) : ℝ :=
  ∫ z : Rect c, Island.gain k θ z.1 z.2 * u (z.1.val,z.2.val) ∂(F.heat : Measure (Rect c))

def signal (F : Flux c) (k : ℝ) (p : ℝ → ℝ) : ℝ :=
  F.output (Island.carried p) - bentInput c k (fun x y => p (x*y))

def sensitivity (c : Cell) (k : ℝ) (p : ℝ → ℝ) : ℝ :=
  bentInput c k (fun x y => deriv p (x*y) * (c.R^2-x^2)*(1+y^2/c.R^2)/2)

def bias (c : Cell) (k θ : ℝ) (p : ℝ → ℝ) : ℝ :=
  action c k (fun z => lineWeight k θ z.1 z.2 *
    (Geometry.normSq k z.1 z.2 * deriv (deriv p) (z.1*z.2) -
      2*k^2*(z.1+z.2)^2*deriv p (z.1*z.2)))

end Flight

open Flight

def FlightTarget : Prop :=
  ∀ (B : FlightBox) (P : PathProfile) (L : ℝ), B.bounded P L →
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Cell) (F : Flux c) (k θ β ω : ℝ), B.contains c k θ →
      F.turns k θ 1 β ω B.Ω → 1 ≤ β →
      β*|β*bulk F k θ (P (k,θ))-action c k (P (k,θ))| ≤ C

def SmoothResponseTarget : Prop :=
  (∀ (B : FlightBox) (p : ℝ → ℝ), ContDiff ℝ 4 p →
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Cell) (F : Flux c) (k θ β ω : ℝ), B.contains c k θ →
      F.turns k θ 1 β ω B.Ω → 1 ≤ β →
      β*|β*signal F k p-(ω*sensitivity c k p+c.a^2*bias c k θ p)| ≤ C) ∧
    ∀ (B : FlightBox) (c : Cell) (k θ : ℝ), B.contains c k θ →
      B.R*B.l/2 ≤ sensitivity c k id ∧ sensitivity c k id ≤ (B.R^2+B.Q^2)/2

end Fusion.Geometry
