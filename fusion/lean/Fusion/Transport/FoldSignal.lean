module

public import Fusion.Transport.AngularChart
public import Fusion.Transport.RoughWave

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Geometry

namespace Angular

def focused (S : Cell) (k z : ℝ) : Prop :=
  S.b ≤ S.w ∧ |z-S.d| ≤ S.w+S.b*(1/2)^S.p ∧ deriv (sampleLabel S k) z = 0

def coefficient (B : FlightBox) (S : Cell) (k z p : ℝ) :=
  S.incident fun x => extent B 1 (pose S k) x*cos (p*(sampleLabel S k x-sampleLabel S k z))

def tuned (B : FlightBox) (S : Cell) (k z κ d P p : ℝ) : Prop :=
  κ*P ≤ p ∧ p ≤ P ∧ d*fold S.w P ≤ coefficient B S k z p

def responseLaw (B : FlightBox) (S : Cell) (k θ z δ c C P p : ℝ) : Prop :=
  ∀ β ω₁ ω₂ : ℝ, 1 ≤ β → S.a*√β*P ≤ δ*β →
    ω₁ ≤ ω₂ → |ω₁| ≤ B.Ω → |ω₂| ≤ B.Ω → |P*ω₁| ≤ δ*β → |P*ω₂| ≤ δ*β →
    let t := sampleLabel S k z
    let D := p*fold S.w P*(ω₂-ω₁)
    let W := fun ω => Wave.prediction S k θ β ω p t
    c*D ≤ β*(W ω₂-W ω₁) ∧ β*(W ω₂-W ω₁) ≤ C*D ∧
    ∀ (ν₁ ν₂ ζ₁ ζ₂ : ℝ) (v₁ v₂ : Flow S) (F₁ F₂ : Flux S),
      0 ≤ ν₁ → 0 ≤ ν₂ → 0 ≤ ζ₁ → 0 ≤ ζ₂ →
      (Flight.DriveRange.mk 1 β ω₁ ν₁ ζ₁).fits k θ v₁ →
      (Flight.DriveRange.mk 1 β ω₂ ν₂ ζ₂).fits k θ v₂ →
      F₁.movingSteady k θ v₁ → F₂.movingSteady k θ v₂ →
      let U := 2+ν₁+ν₂+p*(ζ₁+ζ₂)
      c*D-C*U ≤ β*(F₂.wave p t-F₁.wave p t) ∧ β*(F₂.wave p t-F₁.wave p t) ≤ C*D+C*U

end Angular

open Angular

def FoldSignalTarget : Prop :=
  ∀ (B : FlightBox) (m₀ : ℝ), 0 < m₀ →
    ∃ κ δ d c C : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < d ∧ 0 < c ∧ 0 < C ∧
    ∀ (S : Cell) (k θ z P : ℝ), B.contains S k θ → m₀ ≤ S.m → S.m ≤ 1 → focused S k z →
      0 < P → (∃ p, tuned B S k z κ d P p) ∧
      ∀ p, tuned B S k z κ d P p → responseLaw B S k θ z δ c C P p

end Fusion.Transport
