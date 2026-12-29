module

public import Fusion.Geometry.ThermalFocus

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open CellTest

namespace Strip

def thermalError (c : Cell) (F : Flux c) (k β ω ε U : ℝ) :=
  ε*load F.plus+(1-load F.plus)/4+U*(|ω|+k^2*c.a^2)/β

def cooling (T : Rig) (F : Flux T.c) (μ : Landing T.c) (g : ℝ → ℝ) (β ω ε L U : ℝ) :=
  let c := T.c
  let k := T.E.B.k
  let f := ambient c k
  let h := temperature μ g
  let s := c.a/√β
  let E := thermalError c F k β ω ε U
  (∃ t₀, hottest f t₀) ∧ (∃ t₁, hottest h t₁) ∧
  (∀ t₀ t₁, hottest f t₀ → hottest h t₁ →
    L*peakScale c k s-E ≤ f t₀-h t₁ ∧ f t₀-h t₁ ≤ U*peakScale c k s+E ∧
    L*peakScale c k |cut c t₁-cut c t₀| ≤ U*peakScale c k s+2*E) ∧
  (∀ t ∈ Icc (0:ℝ) 1, -E ≤ f t-h t ∧ f t-h t ≤ U*foldScale c s+E ∧
    ∀ u, 0 < u → (∀ x, |x-c.d| ≤ c.w+c.b → u ≤ |deriv (sampleLabel c k) x|) →
      f t-h t ≤ U*s^2/(s+u*c.w)+E) ∧
  ∀ z, core c z → address c k z ∈ Icc (0:ℝ) 1 ∧
    L*localScale c k z s-E ≤ f (address c k z)-h (address c k z)

end Strip

open Strip

def PeakPowerTarget : Prop :=
  ∀ (B : FlightBox) (m₀ : ℝ), 0 < m₀ → ∃ L U β₀ : ℝ, 0 < L ∧ 0 < U ∧ 1 ≤ β₀ ∧
    ∀ T : Rig, T.ready → launch B m₀ T.c T.E.B.k T.E.θ →
      ∀ β ω, β₀ ≤ β → |ω| ≤ B.Ω → (∃ F, T.runs 1 β ω F) ∧
      ∀ F, T.runs 1 β ω F → ∀ ε, 0 ≤ ε →
        (∃ μ g, calibrated T β (β*ε) F μ g) ∧
        ∀ μ g, calibrated T β (β*ε) F μ g → cooling T F μ g β ω ε L U

end Fusion.Geometry
