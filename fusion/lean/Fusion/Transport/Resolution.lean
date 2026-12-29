module

public import Fusion.Transport.BandEdges

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Geometry CellTest

namespace Island

def kernel (t d v : ℝ) : ℝ := 1/(1+((v-t)/d)^2)

def focus (t d : ℝ) : Test := fun z => kernel t d (z.1*z.2)

def envelope (S : Cell) (k t d : ℝ) : ℝ :=
  bentInput S k fun x y => kernel t d (x*y)

def localHeat {S : Cell} (F : Flux S) (t d : ℝ) : ℝ :=
  ∫ z : Rect S, (z.1.val^2+z.2.val^2)*kernel t d (z.1.val*z.2.val) ∂(F.heat : Measure (Rect S))

def nearFocus (S : Cell) (k θ σ ρ s z r : ℝ) : Prop :=
  |deriv (sampleLabel S k) z| ≤ r/2 ∧
  ∀ x : ℝ, |x-S.d| ≤ S.w+S.b → |x-z| ≤ r/2 →
    2*ρ ≤ |sampleLabel S k x| ∧ |sampleLabel S k x| + 2*ρ ≤ S.R*S.Q ∧
      s ≤ sampleShare S k θ σ x

def coversWidth (S : Cell) (r h : ℝ) : Prop :=
  r ≤ S.w*h ∨ 0 < S.p ∧ r ≤ S.b*h^S.p

def focusedWidth (S : Cell) (z r h : ℝ) : Prop :=
  (2*(S.b+|z-S.d|) ≤ S.w ∧ S.w*h = r) ∨
    (S.w = 0 ∧ 0 < S.p ∧ z = S.d ∧ S.b*h^S.p = r)

end Island

open Island

def LocalizedTarget : Prop :=
  ∀ (S : Cell) (F : Flux S) (k θ : ℝ), Island.admissible S k θ → F.curvedSteady k θ →
    ∀ t d : ℝ, 0 < d → d ≤ S.diameterSq →
      let B := S.factor θ^2*S.diameterSq
      32*B*S.a^2 ≤ d^2 →
      localHeat F t d ≤ B * envelope S k t d ∧
      |F.output (focus t d) - envelope S k t d| ≤ 7*B*S.a^2/d^2 * envelope S k t d

def TransverseTarget : Prop :=
  ∀ R Q Θ : ℝ, 0 < R → 0 < Q → 0 ≤ Θ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Cell) (F : Flux S) (k θ : ℝ), S.R = R → S.Q = Q →
        Island.admissible S k θ → θ ≤ Θ → F.curvedSteady k θ →
        ∀ σ, (σ = 1 ∨ σ = -1) → ∀ H, 0 < H → H ≤ Q → C*S.a ≤ H →
          0 < S.w → ∀ v, 0 < v → (∀ x, |x-S.d| ≤ S.w+S.b → v ≤ |deriv (sampleLabel S k) x|) →
            ∀ y, F.closedBand σ (y-H) (y+H) ≤ 512*R*H/(v*S.w)

def ResolutionTarget : Prop :=
  ∀ R Q Θ ρ s q : ℝ, 0 < R → 0 < Q → 0 ≤ Θ → 0 < ρ → ρ ≤ R*Q → 0 < s → s ≤ 1 → 1 ≤ q →
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Cell) (F : Flux S) (k θ : ℝ), S.R = R → S.Q = Q →
        Island.admissible S k θ → θ ≤ Θ → F.curvedSteady k θ →
        0 < S.m → S.m ≤ 1 → 1 ≤ S.m*q^2 →
        ∀ σ, (σ = 1 ∨ σ = -1) → ∀ H, 0 < H → H ≤ Q → C*S.a ≤ H →
          ∀ h : ℝ, 0 < h →
            let r := √(R*H)
            (coversWidth S r h → ∀ y, F.closedBand σ (y-H) (y+H) ≤ 256*q*h) ∧
            (h ≤ 1 → ∀ z, focusedWidth S z r h → nearFocus S k θ σ ρ s z r →
              let y := σ*sampleLabel S k z/R
              s*h/8 ≤ F.openBand σ (y-H) (y+H))

end Fusion.Transport
