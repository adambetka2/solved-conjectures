module

public import Fusion.Geometry.StripPower
public import Fusion.Transport.Hinge

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open CellTest

namespace Strip

def hottest (f : ℝ → ℝ) (t : ℝ) : Prop := t ∈ Icc (0:ℝ) 1 ∧ IsMaxOn f (Icc 0 1) t

def address (c : Cell) (k x : ℝ) := part (c.R*c.Q) (sampleLabel c k x)

def cut (c : Cell) (t : ℝ) := (2*t-1)*(c.R*c.Q)

def spread (c : Cell) (k : ℝ) := c.w*(c.w+|deriv (sampleLabel c k) c.d|)

def peakScale (c : Cell) (k r : ℝ) := r^2/(r+spread c k)

def foldScale (c : Cell) (r : ℝ) := r*min 1 (√r/c.w)

def localScale (c : Cell) (k z r : ℝ) :=
  r*min 1 (r/(c.w*(|deriv (sampleLabel c k) z|+√r)))

def bandMass (c : Cell) (k t r : ℝ) :=
  bentInput c k (fun x y => lowLabel (r/4) (x*y-cut c t))

def core (c : Cell) (z : ℝ) := |z-c.d| ≤ c.w+c.b*(1/2)^c.p

def launch (B : FlightBox) (m₀ : ℝ) (c : Cell) (k θ : ℝ) :=
  B.contains c k θ ∧ m₀ ≤ c.m ∧ c.m ≤ 1 ∧ c.b ≤ c.w

def concentration (c : Cell) (k L U : ℝ) :=
  let f := ambient c k
  (∃! t, hottest f t) ∧
  (∀ t₀, hottest f t₀ →
    (∀ t, L*peakScale c k |cut c t-cut c t₀| ≤ f t₀-f t) ∧
    (∀ t r, 0 < r → L*peakScale c k r ≤ f t₀-f t+r*bandMass c k t r) ∧
    (∀ r, 0 < r → r*envelope c k (cut c t₀) r ≤ U*peakScale c k r) ∧
    (∀ x, L*c.w^2 ≤ |sampleLabel c k x-cut c t₀|+c.w*|deriv (sampleLabel c k) x|)) ∧
  ∀ z r, core c z → 0 < r → L*localScale c k z r ≤ r*bandMass c k (address c k z) r

end Strip

open Strip

def ThermalFocusTarget : Prop :=
  ∀ (B : FlightBox) (m₀ : ℝ), 0 < m₀ → ∃ L U : ℝ, 0 < L ∧ 0 < U ∧
    ∀ c k θ, launch B m₀ c k θ → concentration c k L U

end Fusion.Geometry
