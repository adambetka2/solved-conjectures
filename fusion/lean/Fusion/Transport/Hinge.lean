module

public import Fusion.Transport.StreamBarrier

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry Set

variable {S : Cell}

def Flux.hingeShift (F : Flux S) (k t : ℝ) : ℝ :=
  F.output (carried (fun x => max (x-t) 0)) - bentInput S k (fun x y => max (x*y-t) 0)

def Flux.hingeCost (F : Flux S) (k ζ : ℝ) : ℝ := (ζ+4*k^2*S.a^2)*F.weighted

def Island.hingeScale (R Q Θ Ω K β d : ℝ) : Prop :=
  streamCost R Q K*d^2+200*(R^2+Q^2)*(K^2+Ω*d) ≤ β*gainFloor R Q Θ*d^2

def HingeFloorTarget : Prop :=
  ∀ (S : Cell) (F : Flux S) (k θ : ℝ) (v : Flow S) (ζ : ℝ),
    Island.admissible S k θ → F.movingSteady k θ v → Island.transverse v ζ →
    ∀ t, -(F.hingeCost k ζ) ≤ F.hingeShift k t

def HingeTarget : Prop :=
  ∀ (S : Cell) (F : Flux S) (k θ Θ Ω K e β ω d : ℝ),
    Island.admissible S k θ → θ ≤ Θ → S.a ≤ K → F.turns k θ e β ω Ω →
    0 < d → d ≤ S.diameterSq → hingeScale S.R S.Q Θ Ω K β d →
    ∀ t : ℝ,
      β*gainFloor S.R S.Q Θ*localHeat F t d ≤ 2*S.diameterSq*envelope S k t d ∧
      F.output (focus t d) ≤ 2*envelope S k t d ∧
      -(F.hingeCost k Ω) ≤ F.hingeShift k t ∧
      F.hingeShift k t ≤ F.hingeCost k Ω + 2*d*envelope S k t d ∧
      (0 < S.m → S.m ≤ 1 → ∀ q h : ℝ, 1 ≤ q → 1 ≤ S.m*q^2 → 0 < h →
        coversWidth S (√d) h → F.hingeShift k t ≤ F.hingeCost k Ω + 128*d*q*h) ∧
      (∀ u, 0 < S.w → 0 < u → (∀ x, |x-S.d| ≤ S.w+S.b → u ≤ |deriv (sampleLabel S k) x|) →
        F.hingeShift k t ≤ F.hingeCost k Ω + 256*d^2/(u*S.w)) ∧
      (0 < S.m → S.m ≤ 1 → 0 < S.w → 0 < S.p → outsideRoot S k →
        F.hingeShift k t ≤ F.hingeCost k Ω + 32*d^2/(S.m*S.b*S.w))

def ResolvedCutTarget : Prop :=
  ∀ (S : Cell) (F G : Flux S) (k θ Θ Ω K e β ω e' β' ω' d : ℝ),
    Island.admissible S k θ → θ ≤ Θ → S.a ≤ K → F.turns k θ e β ω Ω → G.turns k θ e' β' ω' Ω →
    0 < d → d ≤ S.diameterSq → hingeScale S.R S.Q Θ Ω K β d → hingeScale S.R S.Q Θ Ω K β' d →
    ∀ E : Set ℝ, MeasurableSet E → OrdConnected E →
      let D := |F.onLabels E-G.onLabels E|
      (∃ t₁ t₂, D ≤ 6*(envelope S k t₁ d+envelope S k t₂ d)) ∧
      (0 < S.m → S.m ≤ 1 → ∀ q h : ℝ, 1 ≤ q → 1 ≤ S.m*q^2 → 0 < h →
        coversWidth S (√d) h → D ≤ 768*q*h) ∧
      (∀ u, 0 < S.w → 0 < u → (∀ x, |x-S.d| ≤ S.w+S.b → u ≤ |deriv (sampleLabel S k) x|) →
        D ≤ 1536*d/(u*S.w)) ∧
      (0 < S.m → S.m ≤ 1 → 0 < S.w → 0 < S.p → outsideRoot S k →
        D ≤ 192*d/(S.m*S.b*S.w))

def HingeGainTarget : Prop :=
  ∀ R Q Ω K l : ℝ, 0 < R → 0 < Q → 0 ≤ Ω → 0 < K → 0 < l →
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Cell) (F : Flux S) (k θ β ζ : ℝ) (v : Flow S),
        S.R = R → S.Q = Q → S.a ≤ K → Island.admissible S k θ → S.insidePad k l →
        1 ≤ β → limited v (β+Ω) → Island.transverse v ζ → F.movingSteady k θ v →
        let r := C*S.a/√β
        (∀ t, r/48*bentInput S k (fun x y => lowLabel (r/4) (x*y-t)) ≤
          F.hingeShift k t + F.hingeCost k ζ) ∧
        (0 < S.m → S.m ≤ 1 → ∀ h z, 0 < h → h ≤ 1 →
          |deriv (sampleLabel S k) z| ≤ √(r/2)/2 → focusedWidth S z (√(r/2)) h →
          r*h/192 ≤ F.hingeShift k (sampleLabel S k z) + F.hingeCost k ζ)

end Fusion.Transport
