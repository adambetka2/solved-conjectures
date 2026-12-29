module

public import Fusion.Transport.Wave
public import Fusion.Geometry.DirectResponse

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Geometry

namespace Dispersion

abbrev Mode := (ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℝ

def mode (k θ a β u p : ℝ) : Mode :=
  let P := a*p/√β
  let T := p*u/(β*√β)
  ((k,θ),(P,T),a*P,T*u)

def loss (w : Mode) (α L : ℝ) (z : ℝ × ℝ) : ℝ :=
  (w.2.1.1^2 * Geometry.normSq w.1.1 z.1 z.2 +
    w.2.1.2^2*α*(z.1^2+z.2^2)^2)*L

def correction (U : ℝ) (w : Mode) (α L h f b : ℝ) (z : ℝ × ℝ) : ℝ :=
  let s := z.1^2+z.2^2
  (w.2.1.2*(-2*α*(z.1^2-z.2^2)-h*s-2*α*s*f)+
    w.2.2.1*(-2*w.1.1^2*(z.1+z.2)^2-b))*L-w.2.2.2*(z.1*z.2)*s/U^2

def along (U : ℝ) (f : Test) : Test := fun z => Flight.path U f z.1 z.2

def conduct (w : Mode) : Test := fun z =>
  heightSq w.1.1 z.1 z.2 * strength w.1.1 w.1.2 z.1 z.2

def attenuation (w : Mode) : Test := fun z =>
  loss w (conduct w z) (lineWeight w.1.1 w.1.2 z.1 z.2) z

def lag (U : ℝ) (w : Mode) : Test := fun z =>
  correction U w (conduct w z) (lineWeight w.1.1 w.1.2 z.1 z.2)
    (change w.1.1 w.1.2 z.1 z.2) (attenuation w z)
    (Wave.gradient w.1.1 (along U (attenuation w)) z) z

def mark (U : ℝ) (w : Mode) (r b p t : ℝ) : Test := fun z =>
  exp (-along U (attenuation w) z) *
    sin (p*(z.1*z.2-t)+r*Flight.potential U z+b*along U (lag U w) z)

def prediction (S : Cell) (k θ e β ω p t : ℝ) : ℝ :=
  let u := e*ω
  bentInput S k (fun x y =>
    mark (Flight.reach S e) (mode k θ S.a β u p) (p*u/β) (1/√β) p t (Flight.axes e (x,y)))

end Dispersion

def DispersionTarget : Prop :=
  ∀ (B : FlightBox) (M : ℝ), 0 ≤ M → ∃ C : ℝ, 0 < C ∧
    ∀ (S : Cell) (F : Flux S) (k θ e β ω p t : ℝ), B.contains S k θ →
      F.turns k θ e β ω B.Ω → 1 ≤ β → S.a^2*p^2 ≤ M*β → (p*ω)^2 ≤ M*β^3 →
      β*|F.wave p t-Dispersion.prediction S k θ e β ω p t| ≤ C

end Fusion.Transport
