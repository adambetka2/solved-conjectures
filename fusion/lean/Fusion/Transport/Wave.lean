module

public import Fusion.Geometry.Flight

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Geometry

namespace Wave

def spreadPath (R k θ : ℝ) : Test := fun z =>
  Flight.path R (fun w => Geometry.normSq k w.1 w.2 * lineWeight k θ w.1 w.2) z.1 z.2

def timePath (R : ℝ) : Test := fun z =>
  Flight.path R (fun w => w.1^2+w.2^2) z.1 z.2

def gradient (k : ℝ) (u : Test) : Test := fun z =>
  (z.2-z.1)*deriv (diagonal z.1 z.2 (-1) u) 0 +
  heightSq k z.1 z.2*(z.2+z.1)*deriv (diagonal z.1 z.2 1 u) 0

def skewPath (R k θ q : ℝ) : Test := fun z =>
  Flight.path R (fun w => lineWeight k θ w.1 w.2 *
    (-2*k^2*(w.1+w.2)^2-q*gradient k (spreadPath R k θ) w)) z.1 z.2

def phase (R k θ q r b p t : ℝ) : Test := fun z =>
  exp (-q*spreadPath R k θ z) *
    sin (p*(z.1*z.2-t)+r*timePath R z+b*skewPath R k θ q z)

def prediction (S : Cell) (k θ β ω p t : ℝ) : ℝ :=
  bentInput S k (fun x y =>
    phase S.R k θ (S.a^2*p^2/β) (p*ω/β) (S.a^2*p/β) p t (x,y))

def coherent (S : Cell) (k p t δ : ℝ) : Prop :=
  ∀ x, |x-S.d| ≤ S.w+S.b → |p*(sampleLabel S k x-t)| ≤ δ

end Wave

def Flux.wave {S : Cell} (F : Flux S) (p t : ℝ) : ℝ :=
  F.output (carried (fun x => sin (p*(x-t))))

open Wave

def WaveTarget : Prop :=
  ∀ (B : FlightBox) (M : ℝ), 0 ≤ M → ∃ C : ℝ, 0 < C ∧
    ∀ (S : Cell) (F : Flux S) (k θ β ω p t : ℝ), B.contains S k θ →
      F.turns k θ 1 β ω B.Ω → 1 ≤ β → S.a^2*p^2 ≤ M*β → |p*ω| ≤ M*β →
      β*|F.wave p t-prediction S k θ β ω p t| ≤ C

def WaveSlopeTarget : Prop :=
  ∀ B : FlightBox, ∃ δ c C : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < c ∧ 0 < C ∧
    ∀ (S : Cell) (k θ β p t ω₁ ω₂ : ℝ), B.contains S k θ → 1 ≤ β → 0 < p →
      coherent S k p t δ → S.a*√β*p ≤ δ*β →
      ω₁ ≤ ω₂ → |ω₁| ≤ B.Ω → |ω₂| ≤ B.Ω → |p*ω₁| ≤ δ*β → |p*ω₂| ≤ δ*β →
      let P := fun ω => prediction S k θ β ω p t
      c*p*(ω₂-ω₁) ≤ β*(P ω₂-P ω₁) ∧ β*(P ω₂-P ω₁) ≤ C*p*(ω₂-ω₁) ∧
      ∀ F₁ F₂ : Flux S, F₁.movingSteady k θ (swirl S k θ 1 β ω₁) →
        F₂.movingSteady k θ (swirl S k θ 1 β ω₂) →
        c*p*(ω₂-ω₁)-C ≤ β*(F₂.wave p t-F₁.wave p t) ∧
        β*(F₂.wave p t-F₁.wave p t) ≤ C*p*(ω₂-ω₁)+C

end Fusion.Transport
