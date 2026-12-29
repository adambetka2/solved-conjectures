module

public import Fusion.Transport.HotStrip

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island

def InteriorStripTarget : Prop :=
  ∀ (R Q Θ ρ s q δ : ℝ) (p : ℕ), 0 < R → 0 < Q → 0 ≤ Θ → 0 < ρ → ρ ≤ R*Q →
    0 < s → s ≤ 1 → 1 ≤ q → 0 < δ → δ ≤ 1 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Cell) (F : Flux S) (k θ : ℝ), S.R = R → S.Q = Q → S.p = p →
        Island.admissible S k θ → θ ≤ Θ → F.curvedSteady k θ →
        0 < S.m → S.m ≤ 1 → 1 ≤ S.m*q^2 → S.b ≤ S.w →
        ∀ σ, (σ = 1 ∨ σ = -1) → ∀ H, 0 < H → H ≤ Q → C*S.a ≤ H →
          let r := √(R*H)
          r ≤ δ*S.w → ∀ z, |z-S.d| ≤ S.w+S.b-δ*S.w → nearFocus S k θ σ ρ s z r →
            let y := σ*sampleLabel S k z/R
            s*(δ/(64*(p+1)))*(r/S.w) ≤ F.openBand σ (y-H) (y+H)

def ConstantStripTarget : Prop :=
  ∀ R Q Θ ρ s q : ℝ, 0 < R → 0 < Q → 0 ≤ Θ → 0 < ρ → ρ ≤ R*Q →
    0 < s → s ≤ 1 → 1 ≤ q →
    ∃ C : ℝ, 0 < C ∧
      ∀ (S : Cell) (F : Flux S) (k θ : ℝ), S.R = R → S.Q = Q → S.p = 0 →
        Island.admissible S k θ → θ ≤ Θ → F.curvedSteady k θ →
        0 < S.m → S.m ≤ 1 → 1 ≤ S.m*q^2 → S.b ≤ S.w →
        ∀ σ, (σ = 1 ∨ σ = -1) → ∀ H, 0 < H → H ≤ Q → C*S.a ≤ H →
          let r := √(R*H)
          r ≤ S.w → ∀ z, |z-S.d| ≤ S.w+S.b → nearFocus S k θ σ ρ s z r →
            let y := σ*sampleLabel S k z/R
            s/32*(r/S.w) ≤ F.openBand σ (y-H) (y+H)

def EdgeStripTarget : Prop :=
  ∀ R Q Θ : ℝ, 0 < R → 0 < Q → 0 ≤ Θ →
    ∀ (S : Cell) (F : Flux S) (k θ : ℝ), S.R = R → S.Q = Q →
      Island.admissible S k θ → θ ≤ Θ → F.curvedSteady k θ →
      0 < S.m → S.m ≤ 1 → 0 < S.w → 0 < S.p →
      (deriv (sampleLabel S k) (S.d-S.w-S.b) ≤ 0 ∨
        0 ≤ deriv (sampleLabel S k) (S.d+S.w+S.b)) →
      ∀ σ, (σ = 1 ∨ σ = -1) → ∀ H, 0 < H → H ≤ Q → blur R Q Θ*S.a ≤ H →
        ∀ y, F.closedBand σ (y-H) (y+H) ≤ 64*R*H/(S.m*S.b*S.w)

end Fusion.Transport
