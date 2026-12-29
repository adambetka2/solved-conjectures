module

public import Fusion.Geometry.StripReceiver
public import Fusion.Geometry.Flight

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open MeasureTheory CellTest

namespace Strip

variable {c : Cell}

def green (t x : ℝ) : ℝ := min t x - t*x

def deposit (μ : Landing c) (r f : ℝ → ℝ) : ℝ :=
  ∫ z : Segment c.Q × ℝ, f (r z.2) ∂(μ : Measure (Segment c.Q × ℝ))

def right (μ : Landing c) (r : ℝ → ℝ) : ℝ := deposit μ r id

def left (μ : Landing c) (r : ℝ → ℝ) : ℝ := deposit μ r (fun x => 1-x)

def temperature (μ : Landing c) (r : ℝ → ℝ) (t : ℝ) : ℝ := deposit μ r (green t)

def ambient (c : Cell) (k t : ℝ) : ℝ :=
  bentInput c k (fun x y => green t (part (c.R*c.Q) (x*y)))

def price (c : Cell) (k ω δ : ℝ) : ℝ :=
  (|ω|+4*k^2*c.a^2)/(2*(c.R*c.Q)) + c.a^2/(8*(c.R*c.Q)^2*δ)

def base (T : Rig) (β : ℝ) : ℝ :=
  part (T.c.R*T.c.Q) (T.c.labelInput T.E.B.k) +
    T.c.a^2 * Flight.bias T.c T.E.B.k T.E.θ id / (2*(T.c.R*T.c.Q)*β)

def response (T : Rig) : ℝ :=
  Flight.sensitivity T.c T.E.B.k id / (2*(T.c.R*T.c.Q))

def center (T : Rig) (β ω : ℝ) : ℝ := base T β + response T*ω/β

def ledger (F : Flux c) (μ : Landing c) (r : ℝ → ℝ) (k β ω ρ : ℝ) : Prop :=
  let p := load F.plus
  let v := part (c.R*c.Q) F.labelMoment
  0 ≤ right μ r ∧ 0 ≤ left μ r ∧ right μ r + left μ r = p ∧ p ≤ 1 ∧
  |right μ r - v| ≤ ρ/β*p + (1-p) ∧ |left μ r - (1-v)| ≤ ρ/β*p + (1-p) ∧
  ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ temperature μ r t ∧ temperature μ r t ≤ p/4 ∧
    ∀ δ : ℝ, 0 < δ → |temperature μ r t - ambient c k t| ≤
      ρ/β*p + (1-p)/4 + δ/2 + price c k ω δ * F.weighted

def budget (T : Rig) (F : Flux T.c) (μ : Landing T.c) (r : ℝ → ℝ) (β ω ρ C : ℝ) : Prop :=
  1-load F.plus ≤ C/β^2 ∧ |right μ r - center T β ω| ≤ ρ/β+C/β^2 ∧
  |left μ r - (1-center T β ω)| ≤ ρ/β+C/β^2 ∧
  ∀ t ∈ Icc (0:ℝ) 1, |temperature μ r t - ambient T.c T.E.B.k t| ≤
    ρ/β+C*(1/β+T.c.a/√β)

end Strip

open Strip

def StripPowerTarget : Prop :=
  (∀ T : Rig, T.ready → ∀ β ω, 0 ≤ β →
    (∃ F, T.runs 1 β ω F) ∧ ∀ F, T.runs 1 β ω F → 0 < β →
      ∀ ρ μ r, 0 ≤ ρ → calibrated T β ρ F μ r → ledger F μ r T.E.B.k β ω ρ) ∧
  ∀ B : FlightBox, ∃ C : ℝ, 0 < C ∧ ∀ T : Rig, T.ready → B.contains T.c T.E.B.k T.E.θ →
    0 < response T ∧ ∀ β ω F, 1 ≤ β → |ω| ≤ B.Ω → T.runs 1 β ω F →
      ∀ ρ μ r, 0 ≤ ρ → calibrated T β ρ F μ r → budget T F μ r β ω ρ C

end Fusion.Geometry
