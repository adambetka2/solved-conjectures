module

public import Fusion.Transport.Wave
public import Fusion.Transport.LowExposure
public import Fusion.Geometry.DirectResponse

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Geometry

def RoughExposureTarget : Prop :=
  ∀ B : FlightBox, ∃ C : ℝ, 0 < C ∧
    ∀ (S : Cell) (F : Flux S) (k θ : ℝ) (d : Flight.DriveRange) (v : Flow S),
      B.contains S k θ → d.valid → |d.ω| ≤ B.Ω → d.fits k θ v → F.movingSteady k θ v →
      2*d.ν ≤ d.β → 2*rapidFloor B.R B.Q B.Θ B.K ≤ d.β →
      d.β*F.weighted ≤ 4*(B.R^2+B.Q^2)/gainFloor B.R B.Q B.Θ ∧
      d.β^2*F.lowHeat B.l ≤ C*(1+d.ζ) ∧ d.β*(1-F.leader d.e) ≤ C*(1+d.ζ)

def RoughWaveTarget : Prop :=
  ∀ (B : FlightBox) (M : ℝ), 0 ≤ M → ∃ C : ℝ, 0 < C ∧
    ∀ (S : Cell) (F : Flux S) (k θ : ℝ) (d : Flight.DriveRange) (v : Flow S) (p t : ℝ),
      B.contains S k θ → d.valid → d.e = 1 → 1 ≤ d.β → |d.ω| ≤ B.Ω →
      d.fits k θ v → F.movingSteady k θ v → S.a^2*p^2 ≤ M*d.β → |p*d.ω| ≤ M*d.β →
      d.β*|F.wave p t-Wave.prediction S k θ d.β d.ω p t| ≤ C*(1+d.ν+|p| *d.ζ)

end Fusion.Transport
