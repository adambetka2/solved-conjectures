module

public import Fusion.Geometry.DirectResponse
public import Fusion.Geometry.BentSlopes
public import Fusion.Transport.TiltRate
public import Fusion.Transport.Probe

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open CellTest MeasureTheory

namespace Beam

def entry (c : Cell) (k u : ℝ) : ℝ × ℝ := (Source.inputX c k u, Source.inputY c k u)

def width (B : FlightBox) (c : Cell) (β h : ℝ) : ℝ := h+(c.a+B.l/β)/√β

def shifted (c : Cell) (e β ω : ℝ) : Test := fun z =>
  z.1*z.2 + e*ω*stream c e z/(2*β)

def focus (c : Cell) (k e β ω : ℝ) : ℝ :=
  sampleLabel c k c.d + e*ω*Flight.receiver c e (entry c k c.d)/β

def gauge (s m : ℝ) (u : Test) : Test := fun z => exp (s*|u z-m|)

end Beam

open Beam

def CenteredExitTarget : Prop :=
  ∀ B : FlightBox, ∃ δ C b₀ : ℝ, 0 < δ ∧ 0 < C ∧ 0 < b₀ ∧
    ∀ (c : Cell) (F : Flux c) (k θ e β ω t h : ℝ), B.contains c k θ →
      F.turns k θ e β ω B.Ω → b₀ ≤ β → 0 ≤ h → Probe.feed c k t h →
      let s := δ / width B c β h
      let Z := shifted c e β ω
      F.output (gauge s (Z (entry c k c.d)) Z) ≤ C ∧
      F.output (gauge s (focus c k e β ω) (carried id)) ≤ C

end Fusion.Geometry
