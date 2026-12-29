module

public import Fusion.Transport.PhaseRate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Dispersion

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {w : Mode} {x y k θ a e β ω p t : ℝ} {z : ℝ × ℝ} {S : Cell} {F : Flux S} {u : Test}

def attenuationError (B : FlightBox) (w : Mode) (z : ℝ × ℝ) :=
  -(speed w z*Wave.run (damping B w) z)-w.2.1.1^2*Geometry.normSq w.1.1 z.1 z.2-
    w.2.1.2^2*coupling w z*(Wave.run (duration B) z)^2

def travelError (B : FlightBox) (w : Mode) (z : ℝ × ℝ) :=
  speed w z*w.2.1.2*(z.1^2+z.2^2+Wave.run (duration B) z)

def lagError (B : FlightBox) (w : Mode) (z : ℝ × ℝ) :=
  let v := duration B
  let d := damping B w
  speed w z*Wave.run (delay B w) z +
    w.2.1.2*(coupling w z*acceleration v z+smoothChange w z*Wave.run v z-
      2*coupling w z*Wave.run d z*Wave.run v z) +
    w.2.2.2*speed w z*Wave.channel v z+
    w.2.2.1*(-2*w.1.1^2*(z.1+z.2)^2-Wave.gradient w.1.1 d z)

def realCost (B : FlightBox) (w : Mode) (a u b : ℝ) (z : ℝ × ℝ) :=
  let d := damping B w
  let v := duration B
  let j := delay B w
  (-slow w a u d z)+joint w a d d z -
    2*coupling w z*w.2.1.2*Wave.run v z*Wave.run j z-
    coupling w z*b^2*(Wave.run j z)^2-
    w.2.1.1^2*u^2*b^2*cross w v v z-
    2*a^2*w.2.1.2*cross w v j z-a^2*b^2*cross w j j z-
    w.2.1.1^2*u*Wave.gradient w.1.1 v z-w.2.2.1*Wave.gradient w.1.1 j z

def imagCost (B : FlightBox) (w : Mode) (a u b : ℝ) (z : ℝ × ℝ) :=
  let d := damping B w
  let v := duration B
  let j := delay B w
  b*(slow w a u j z-2*joint w a d j z)+
    w.2.2.1*u*b*(perpendicular w.1.1 v z.1 z.2-2*cross w d v z)

structure Scaled (w : Mode) (a u p v : ℝ) : Prop where
  positive : 0 < v
  lateral : w.2.1.1 = a*p/v
  orbital : w.2.1.2 = p*u/v^3
  bias : w.2.2.1 = a*(a*p/v)
  drive : w.2.2.2 = p*u/v^3*u

theorem mode_scaled (k θ a u p : ℝ) (hβ : 0 < β) :
    Scaled (mode k θ a β u p) a u p (√β) := by
  refine ⟨sqrt_pos_of_pos hβ,rfl,?_,rfl,?_⟩ <;> simp only [mode,pow_succ,sq_sqrt hβ.le]

set_option maxHeartbeats 1300000 in
theorem scaled_real {u v : ℝ} (h : Scaled w a u p v) (B : FlightBox) (t x y : ℝ) :
    let d := damping B w
    let l := phase B w (p*u/v^2) (1/v) p t
    (-rate w a (v^2) u d (x,y))+joint w a d d (x,y)-joint w a l l (x,y) =
      realCost B w a u (1/v) (x,y)+v^2*attenuationError B w (x,y) := by
  have hv := h.positive
  dsimp only [rate,joint,realCost,attenuationError]
  rw [(phase_orbit _ _ _ _ _ _ x y).1,phase_square,h.lateral,h.orbital,h.bias]
  field_simp
  ring

set_option maxHeartbeats 1300000 in
theorem scaled_imag {u v : ℝ} (h : Scaled w a u p v) (B : FlightBox) (t x y : ℝ) :
    let d := damping B w
    let l := phase B w (p*u/v^2) (1/v) p t
    rate w a (v^2) u l (x,y)-2*joint w a d l (x,y) =
      imagCost B w a u (1/v) (x,y)+v*lagError B w (x,y)+v^3*travelError B w (x,y) := by
  have hv := h.positive
  dsimp only [rate,slow,joint,imagCost,lagError,travelError]
  rw [(phase_orbit _ _ _ _ _ _ x y).1,(phase_orbit _ _ _ _ _ _ x y).2,
    phase_channel,phase_perp _ _ _ _ _ _ (x,y),phase_cross,h.orbital,h.bias,h.drive]
  field_simp
  ring

end Dispersion

end Fusion.Transport
