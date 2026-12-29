module

public import Fusion.Geometry.Electric
public import Fusion.Transport.Voltage

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Real Transport Island

def ComponentTarget : Prop :=
  ∀ (D : Drive) (c : Cell) (e : ℝ), D.valid c → |e| = 1 →
    ∀ E : ElectricField,
    let v := D.flow c e E
    (∀ ω η, Island.transverse (v - crossed c D.B.k D.θ (e*ω)) η ↔
      0 ≤ η ∧ ∀ z : Rect c,
        let x := D.B.backX z.1 z.2
        let y := D.B.backY z.1 z.2
        let r := strength D.B.k D.θ z.1 z.2
        let h := √(heightSq D.B.k z.1 z.2)
        let s := z.1.val^2 + z.2.val^2
        |D.scale * D.metric * D.ℓ * D.component E x y - ω * h * r * s| ≤ η * s) ∧
    ((∀ z : Rect c, (E (D.B.backX z.1 z.2) (D.B.backY z.1 z.2)).2.2 = 0) →
      (Island.transverse v 0 ↔
        ∀ z : Rect c,
          let x := D.B.backX z.1 z.2
          let y := D.B.backY z.1 z.2
          D.B.U x y * (E x y).1 + D.B.V x y * (E x y).2.1 = 0))

def PotentialTarget : Prop :=
  ∀ (D : Drive) (c : Cell) (e : ℝ), D.valid c → |e| = 1 →
    (∀ (p : ℝ) (Φ : ℝ → ℝ), Differentiable ℝ Φ →
      let v := D.flow c e (D.planar p Φ)
      let ω := D.scale * D.metric * p
      Island.transverse (v - crossed c D.B.k D.θ (e*ω)) 0 ∧
      ∀ z : Rect c,
        let q := D.scale * D.metric * deriv Φ (z.1.val * z.2.val)
        let r := strength D.B.k D.θ z.1 z.2
        let h := √(heightSq D.B.k z.1 z.2)
        v z = (e * h * r * (ω * z.2 - q * z.1), e * h * r * (ω * z.1 + q * z.2)) ∧
          (v z).1^2 + (v z).2^2 = h^2 * r^2 * (ω^2 + q^2) * (z.1.val^2 + z.2.val^2)) ∧
    (∀ g : ℝ,
      let v := D.flow c e (Drive.axialField g)
      let ω := D.scale * g / D.ℓ
      let h₀ := √(1 - curvature D.B.k c.R c.Q)
      limited v |ω| ∧ limited (v - crossed c D.B.k D.θ (e*ω)) (|ω| * (1-h₀)) ∧
      ∀ z : Rect c,
        let a := D.B.k ^ 2 * (z.1.val + z.2.val)^3 / 2
        let r := strength D.B.k D.θ z.1 z.2
        v z = (e * ω * r * (z.2 - a), e * ω * r * (z.1 - a)) ∧
          across v z = e * ω * r * normSq D.B.k z.1 z.2)

end Fusion.Geometry
