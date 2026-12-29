module

public import Fusion.Transport.CurvedShare
public import Fusion.Transport.FluxTests

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open CellTest Geometry

namespace Island

def strength (k θ x y : ℝ) : ℝ :=
  1 / (1 + θ*Geometry.normSq k x y)

def change (k θ x y : ℝ) : ℝ :=
  let r := strength k θ x y
  let d := x^2-y^2
  (-(k^2))*d*r - 2*θ*r^2*(heightSq k x y)^2*d

def orbit (x y : ℝ) (u : Test) (t : ℝ) : ℝ := u (x*exp t,y*exp (-t))

def parallel (k θ : ℝ) (u : Test) (x y : ℝ) : ℝ :=
  heightSq k x y * strength k θ x y * deriv (deriv (orbit x y u)) 0 +
    change k θ x y * deriv (orbit x y u) 0

def diagonal (x y i : ℝ) (u : Test) (t : ℝ) : ℝ := u (x+t,y+i*t)

def perpendicular (k : ℝ) (u : Test) (x y : ℝ) : ℝ :=
  (deriv (deriv (diagonal x y (-1) u)) 0 +
    heightSq k x y * deriv (deriv (diagonal x y 1 u)) 0) / 2 -
    k^2*(x+y)*deriv (diagonal x y 1 u) 0

def generator {S : Cell} (k θ : ℝ) (u : Test) (z : Rect S) : ℝ :=
  parallel k θ u z.1 z.2 + S.a^2 * perpendicular k u z.1 z.2

def radius (k x y : ℝ) : ℝ := x^2+y^2 + k^2*(x^2+y^2)^2

def operate (k θ a : ℝ) (f g : ℝ → ℝ) (x y : ℝ) : ℝ :=
  let u := deriv f x * g y
  let v := f x * deriv g y
  let w := deriv f x * deriv g y
  let p := deriv (deriv f) x * g y
  let q := f x * deriv (deriv g) y
  heightSq k x y * strength k θ x y *
    (x^2*p + y^2*q - 2*x*y*w + x*u + y*v) + change k θ x y * (x*u - y*v) +
    a^2*((1-k^2*(x+y)^2/2)*(p+q) - k^2*(x+y)^2*w - k^2*(x+y)*(u+v))

def admissible (S : Cell) (k θ : ℝ) : Prop :=
  0 < k ∧ k*(S.R+S.Q) ≤ 1/2 ∧ 0 ≤ θ ∧ bendsInside S k

end Island

def Flux.curvedSteady {S : Cell} (F : Flux S) (k θ : ℝ) : Prop :=
  ∀ u : Test, ContDiff ℝ 2 u →
    Integrable (Island.generator k θ u) (F.heat : Measure (Rect S)) ∧
    F.output u = bentInput S k (fun x y => u (x,y)) +
      ∫ z, Island.generator k θ u z ∂(F.heat : Measure (Rect S))

def IslandTarget : Prop :=
  ∀ (S : Cell) (k θ : ℝ), Island.admissible S k θ →
    (∀ σ, branch σ → 0 ≤ S.curvedReference k θ σ ∧ S.curvedReference k θ σ ≤ 1) ∧
    (∀ f g : ℝ → ℝ, ContDiff ℝ 2 f → ContDiff ℝ 2 g → ∀ z : Rect S,
      Island.generator k θ (tensor f g) z = Island.operate k θ S.a f g z.1 z.2) ∧
    (∃ F : Flux S, F.curvedSteady k θ) ∧
    ∀ F : Flux S, F.curvedSteady k θ → F.total = 1 ∧
      3*S.a^2*load F.heat + 3*F.weighted/S.factor θ^2 ≤
        S.diameterSq + k^2*S.diameterSq^2 - bentInput S k (Island.radius k)

def CurveTarget : Prop :=
  ∀ (R Q Θ ρ : ℝ), 0 < R → 0 < Q → 0 ≤ Θ → 0 < ρ → ρ ≤ R*Q →
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : Cell) (F : Flux S) (k θ : ℝ), S.R = R → S.Q = Q →
        Island.admissible S k θ → θ ≤ Θ → F.curvedSteady k θ → ∀ σ, branch σ →
        |F.observed σ - S.curvedReference k θ σ| ≤
          S.curvedLabels k ρ + S.curvedCorners k ρ + C*S.a^2) ∧
    ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
      ∀ (S : Cell) (F : Flux S) (k θ : ℝ), S.R = R → S.Q = Q → S.a ≤ A →
        Island.admissible S k θ → θ ≤ Θ → F.curvedSteady k θ → ∀ σ, branch σ →
        |F.observed σ - S.curvedReference k θ σ| ≤
          S.curvedLabels k ρ + S.curvedCorners k ρ + ε

end Fusion.Transport
