module

public import Fusion.Geometry.CenteredExit
public import Fusion.Transport.SwirlPrice

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open CellTest MeasureTheory Probe

namespace Beam

def off {c : Cell} (F : Flux c) (e : ℝ) : Flux c :=
  if e = 1 then {F with plus := 0} else {F with high := 0}

def ratio (c : Cell) (β ω ω' : ℝ) : ℝ := |ω-ω'|/(c.a*√β)

def stepSize (B : FlightBox) (c : Cell) (β ω ω' h : ℝ) : ℝ :=
  |ω-ω'|/β + width B c β h*min 1 (ratio c β ω ω')

def obscurity (B : FlightBox) (c : Cell) (β ω ω' : ℝ) : ℝ :=
  exp (-(plateDecay B.R B.Q B.Θ B.K B.l)*β/2)*min 1 (ratio c β ω ω')

end Beam

open Beam

def ExitStabilityTarget : Prop :=
  ∀ B : FlightBox, ∃ C b₀ : ℝ, 0 < C ∧ 0 < b₀ ∧
    ∀ (c : Cell) (F : Flux c) (k θ e β ω ω' : ℝ), B.contains c k θ →
      F.turns k θ e β ω B.Ω → b₀ ≤ β → |ω'| ≤ B.Ω →
      ∃ G : Flux c, G.turns k θ e β ω' B.Ω ∧ F.aligned G ∧
        β*gainFloor B.R B.Q B.Θ*c.a^2*F.distance G^2 ≤
          (B.R^2+B.Q^2)* |ω-ω'|^2 ∧
        (off F e).distance (off G e) ≤ C*obscurity B c β ω ω' ∧
        ∀ t h : ℝ, 0 ≤ h → feed c k t h → ∀ (L : NNReal) (f : ℝ → ℝ), LipschitzWith L f →
          |F.output (carried f)-G.output (carried f)| ≤
            C*(L:ℝ)*stepSize B c β ω ω' h

end Fusion.Geometry
