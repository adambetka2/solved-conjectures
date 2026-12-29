module

public import Fusion.Geometry.Pullback
public import Fusion.Geometry.ReturnChart
public import Fusion.Transport.Drift

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Real Transport CellTest

abbrev ElectricField := ℝ → ℝ → ℝ × ℝ × ℝ

structure Drive where
  B : Magnet
  ℓ : ℝ
  G : ℝ
  C : ℝ
  κ : ℝ
  length : 0 < ℓ
  gradient : 0 < G
  capacity : 0 < C
  conduction : 0 < κ

namespace Drive

variable (D : Drive) (c : Cell) (e : ℝ) (E : ElectricField)

def valid : Prop := 0 < D.B.k ∧ D.B.k * (c.R + c.Q) ≤ 1 / 2

def metric : ℝ := 1 + D.B.m ^ 2

def θ : ℝ := D.B.inverseGuide D.ℓ

def scale : ℝ := D.C / (D.κ * D.G * D.ℓ)

def norm (x y : ℝ) : ℝ := D.B.U x y ^ 2 + D.B.V x y ^ 2 + D.ℓ ^ 2

def velocity (x y : ℝ) : ℝ × ℝ :=
  let w := e * D.C / (D.κ * D.G * D.norm x y)
  let a := E x y
  (w * (D.ℓ * a.2.1 - D.B.V x y * a.2.2), w * (D.B.U x y * a.2.2 - D.ℓ * a.1))

def component (x y : ℝ) : ℝ :=
  let a := E x y
  a.2.2 - D.ℓ * (D.B.U x y * a.1 + D.B.V x y * a.2.1 + D.ℓ * a.2.2) / D.norm x y

def action (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  let p := D.velocity e E x y
  deriv (fun t => f (x + t * p.1) (y + t * p.2)) 0

def flow : Island.Flow c := fun z =>
  let x := D.B.backX z.1 z.2
  let y := D.B.backY z.1 z.2
  (D.action e E D.B.X x y, D.action e E D.B.Y x y)

def near (E' : ElectricField) (ρ : ℝ) : Prop :=
  ∀ z : Rect c,
    let x := D.B.backX z.1 z.2
    let y := D.B.backY z.1 z.2
    let w := E x y - E' x y
    w.1^2 + w.2.1^2 + w.2.2^2 ≤ ρ^2 * (z.1.val^2 + z.2.val^2)

def imposed (p : ℝ) (Φ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  p * (D.B.X x y ^ 2 - D.B.Y x y ^ 2) / 2 + Φ (D.B.X x y * D.B.Y x y)

def planar (p : ℝ) (Φ : ℝ → ℝ) : ElectricField := fun x y =>
  (-deriv (fun t => D.imposed p Φ t y) x, -deriv (D.imposed p Φ x) y, 0)

def axialField (g : ℝ) : ElectricField := fun _ _ => (0,0,g)

end Drive

def ElectricTarget : Prop :=
  ∀ (D : Drive) (c : Cell) (e : ℝ), D.valid c → |e| = 1 →
    ∀ E : ElectricField,
    let v := D.flow c e E
    (∀ a₀, 0 < a₀ → c.a = layer a₀ D.B.m → ∀ f : Test, ContDiff ℝ 2 f → ∀ z : Rect c,
      let x := D.B.backX z.1 z.2
      let y := D.B.backY z.1 z.2
      D.B.walk D.ℓ a₀ (D.B.lift f) x y + D.action e E (D.B.lift f) x y =
        Island.moving D.B.k D.θ v f z) ∧
    (∀ z : Rect c,
      let x := D.B.backX z.1 z.2
      let y := D.B.backY z.1 z.2
      z.2.val * (v z).1 + z.1.val * (v z).2 = e * D.scale * D.metric * D.ℓ * D.component E x y) ∧
    (∀ E' ρ, 0 ≤ ρ → D.near c E E' ρ →
      Island.limited (v - D.flow c e E') (D.scale * √D.metric * ρ))

end Fusion.Geometry
