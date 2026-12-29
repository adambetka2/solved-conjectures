module

public import Fusion.Transport.Dispersion
public import Fusion.Geometry.BentSlopes

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Geometry

namespace Angular

def fold (w p : ℝ) : ℝ := 1/max 1 (w*√|p|)

def straight (w p : ℝ) : ℝ := 1/max 1 (w*|p|)

def separated (S : Cell) (k s₀ : ℝ) : Prop :=
  ∀ x ∈ Source.chartInterval S, s₀ ≤ |deriv (sampleLabel S k) x|

def contrast (β p ω₁ ω₂ : ℝ) := min 1 (|p| * |ω₂-ω₁|/β)

end Angular

open Angular

def AngularTarget : Prop :=
  ∀ (B : FlightBox) (M m₀ s₀ : ℝ), 0 ≤ M → 0 < m₀ → 0 < s₀ →
    ∃ C β₀ : ℝ, 0 < C ∧ 1 ≤ β₀ ∧
    ∀ (S : Cell) (F G : Flux S) (k θ e β ω₁ ω₂ p t : ℝ),
      B.contains S k θ → m₀ ≤ S.m → S.m ≤ 1 → 0 < S.w → β₀ ≤ β →
      S.a^2*p^2 ≤ M*β → (p*ω₁)^2 ≤ M*β^3 → (p*ω₂)^2 ≤ M*β^3 →
      F.turns k θ e β ω₁ B.Ω → G.turns k θ e β ω₂ B.Ω →
      let Y := |F.wave p t-G.wave p t|
      let Δ := contrast β p ω₁ ω₂
      Y ≤ C*(1/β+Δ*fold S.w p) ∧
      (separated S k s₀ → Y ≤ C*(1/β+Δ*straight S.w p))

end Fusion.Transport
