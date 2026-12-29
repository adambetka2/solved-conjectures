module

public import Fusion.Transport.Leakage

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

def lowLabel (ρ t : ℝ) : ℝ := max 0 (min 1 (2 - |t| / ρ))

def Cell.labelMass (S : Cell) (ρ : ℝ) : ℝ :=
  S.incident fun x => lowLabel ρ (x * S.sourceY x)

end Fusion.Transport
