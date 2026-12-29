module

public import Fusion.Geometry.Arrival
public import Fusion.Transport.Band

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set MeasureTheory

abbrev Landing (c : Cell) := FiniteMeasure (Segment c.Q × ℝ)

def Hardware.lands (D : Hardware) (V : ℝ) (B : Magnet) (s : ℝ) {c : Cell} (F : Flux c)
    (μ : Landing c) : Prop :=
  Measure.map Prod.fst (μ : Measure (Segment c.Q × ℝ)) = ↑(oriented F.plus F.minus s) ∧
  ∀ᵐ z ∂(μ : Measure (Segment c.Q × ℝ)), D.reaches V B s z.1.val z.2

def openMass {c : Cell} (μ : Landing c) (α β : ℝ) : ℝ :=
  (μ : Measure (Segment c.Q × ℝ)).real {p | α < p.2 ∧ p.2 < β}

def closedMass {c : Cell} (μ : Landing c) (α β : ℝ) : ℝ :=
  (μ : Measure (Segment c.Q × ℝ)).real {p | α ≤ p.2 ∧ p.2 ≤ β}

def RegistrationTarget : Prop :=
  ∀ (D : Hardware) (S : Section) (K V ρ h l : ℝ), D.bendFits S K → D.legFits S K V →
    D.planeError S K V < D.planeDistance S → D.bendBand S ρ h l →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ Ioc 0 K, ∀ A Z u s : ℝ, S.state S.M A Z → |u| ≤ S.I →
      (s = 1 ∨ s = -1) → ∀ a (ha : 0 < a), ∀ c, (D.narrow a ha).bendMatch S A Z u c →
        ∀ F : Flux c, F.curvedSteady k (D.coefficient S) →
          let B := Magnet.mk k S.M A Z u
          let ψ := B.register D.C.D D.P.R s
          (∃ μ, D.lands V B s F μ) ∧
          ∀ μ, D.lands V B s F μ → ∀ α ∈ D.slab K V B s, ∀ β ∈ D.slab K V B s, α < β →
            ∀ δ r b : ℝ, 0 < δ → 0 ≤ r → openMass μ α β - r ≤ b → b ≤ closedMass μ α β + r →
            let e := 4 * h + C * (1 + D.C.Q / δ) ^ 2 * c.a ^ 2
            let g := D.labelError V + δ
            c.bentBand k (D.coefficient S) s (ψ α + g) (ψ β - g) - e - r ≤ b ∧
              b ≤ c.bentBand k (D.coefficient S) s (ψ α - g) (ψ β + g) + e + r

end Fusion.Geometry
