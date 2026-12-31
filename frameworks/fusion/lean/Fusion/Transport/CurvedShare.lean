module

public import Fusion.Geometry.Pendulum
public import Fusion.Transport.Resistance

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Geometry

def lineWeight (k θ x y : ℝ) : ℝ :=
  (1 + θ*Geometry.normSq k x y) / √(heightSq k x y)

def curvedCrossing (k θ Q x y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(log Q - log y), lineWeight k θ (x * exp (-t)) (y * exp t)

def curvedShare (k θ R Q σ x y : ℝ) : ℝ :=
  if 0 < |x*y| ∧ |x*y| < R*Q ∧ (σ = 0 ∨ 0 < σ*x) then
    curvedCrossing k θ Q x y / (curvedCrossing k θ Q x y + curvedCrossing k θ R y x)
  else 0

def curvature (k R Q : ℝ) : ℝ := k^2*(R+Q)^2

namespace Cell

variable (S : Cell)

def curvedReference (k θ σ : ℝ) : ℝ :=
  bentInput S k (curvedShare k θ S.R S.Q σ)

def curvedLabels (k ρ : ℝ) : ℝ :=
  bentInput S k (fun x y => lowLabel ρ (x*y))

def curvedCorners (k ρ : ℝ) : ℝ :=
  bentInput S k (fun x y => lowLabel ρ (S.R*S.Q - |x*y|))

end Cell

def CurvedOddsTarget : Prop :=
  ∀ (k θ R Q x y : ℝ), 0 < R → 0 < Q → 0 ≤ k → k*(R+Q) ≤ 1/2 → 0 ≤ θ →
    |x| ≤ R → |y| ≤ Q →
    let z := curvature k R Q
    (y ≠ 0 → √(1-z)*crossing θ Q x y ≤ curvedCrossing k θ Q x y ∧
      curvedCrossing k θ Q x y ≤ crossing θ Q x y / √(1-z)) ∧
    ∀ σ, branch σ →
      let b := share θ R Q σ x y
      let p := curvedShare k θ R Q σ x y
      0 ≤ p ∧ p ≤ 1 ∧ (k = 0 → p = b) ∧
      ∀ t, 0 ≤ t → t ≤ b → (1-z)*t/(1-z*t) ≤ p ∧ p ≤ b/(1-z+z*b)

end Fusion.Transport
