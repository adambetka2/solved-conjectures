module

public import Fusion.Transport.Voltage
public import Fusion.Transport.SpotWindow

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry

variable {S : Cell}

def Cell.insidePad (S : Cell) (k l : ℝ) : Prop :=
  ∀ x, |x-S.d| ≤ S.w+S.b →
    let X := bentX k x (S.sourceY x)
    let Y := bentY k x (S.sourceY x)
    l ≤ X ∧ X+l ≤ S.R ∧ l ≤ Y ∧ Y+l ≤ S.Q

structure Flux.shelteredFlow (F : Flux S) (k θ Θ ν l ζ : ℝ) (v : Flow S) : Prop where
  valid : Island.admissible S k θ
  ceiling : θ ≤ Θ
  pad : S.insidePad k l
  speed : limited v ν
  cross : Island.transverse v ζ
  steady : F.movingSteady k θ v

def shearError (S : Cell) (k ζ t H C : ℝ) : ℝ :=
  C*((S.a/H)^2+S.R*ζ/H)*envelope S k t (S.R*H)

def Cell.spotMean (S : Cell) (k t H : ℝ) : ℝ :=
  bentInput S k fun x y => spot S.R 1 t H (x*y)

def ShearTransferTarget : Prop :=
  ∀ R Q Θ ν l : ℝ, 0 < R → 0 < Q → 0 ≤ Θ → 0 ≤ ν → 0 < l →
    ∃ s C : ℝ, s ∈ Set.Ioc 0 (1/4) ∧ 0 < C ∧
      ∀ (S : Cell) (F : Flux S) (k θ ζ : ℝ) (v : Flow S), S.R = R → S.Q = Q →
        F.shelteredFlow k θ Θ ν l ζ v → ∀ t H : ℝ, |t| ≤ R*Q → 0 < H → H ≤ 2*Q →
          C*(S.a+S.R*ζ) ≤ H →
          let e := shearError S k ζ t H C
          |F.output (focus t (R*H))-envelope S k t (R*H)| ≤ e ∧
          2*s*S.spotMean k t H-e ≤ F.openBand 1 (t/R-H) (t/R+H) ∧
          2*s*S.spotMean k t H-e ≤ F.escape

def shearUpper (R Q Θ ν l s C : ℝ) : Prop :=
  ∀ (S : Cell) (F : Flux S) (k θ ζ : ℝ) (v : Flow S), S.R = R → S.Q = Q →
    F.shelteredFlow k θ Θ ν l ζ v →
    (C*(S.a+S.R*ζ) ≤ Q → s ≤ F.observed 0 ∧ s ≤ F.escape) ∧
    ∀ σ, (σ = 1 ∨ σ = -1) → ∀ H, 0 < H → H ≤ Q → C*(S.a+S.R*ζ) ≤ H →
      ∀ y, let M := F.closedBand σ (y-H) (y+H)
           let r := √(R*H)
           (∀ u, 0 < S.w → 0 < u → (∀ x, |x-S.d| ≤ S.w+S.b → u ≤ |deriv (sampleLabel S k) x|) →
             M ≤ 512*R*H/(u*S.w)) ∧
           (0 < S.m → S.m ≤ 1 → 0 < S.w → 0 < S.p →
             (deriv (sampleLabel S k) (S.d-S.w-S.b) ≤ 0 ∨
               0 ≤ deriv (sampleLabel S k) (S.d+S.w+S.b)) → M ≤ 64*R*H/(S.m*S.b*S.w)) ∧
           (0 < S.m → S.m ≤ 1 → ∀ q h : ℝ, 1 ≤ q → 1 ≤ S.m*q^2 → 0 < h →
             coversWidth S r h → M ≤ 256*q*h)

def shearLower (R Q Θ ν l s q C : ℝ) : Prop :=
  ∀ (S : Cell) (F : Flux S) (k θ ζ : ℝ) (v : Flow S), S.R = R → S.Q = Q →
    F.shelteredFlow k θ Θ ν l ζ v → 0 < S.m → S.m ≤ 1 → 1 ≤ S.m*q^2 →
    ∀ H, 0 < H → H ≤ Q → C*(S.a+S.R*ζ) ≤ H →
      let r := √(R*H)
      ∀ z, |deriv (sampleLabel S k) z| ≤ r/2 →
        let y := sampleLabel S k z/R
        let M := F.openBand 1 (y-H) (y+H)
        (∀ h, 0 < h → h ≤ 1 → focusedWidth S z r h → s*h/8 ≤ M) ∧
        (S.b ≤ S.w → S.p = 0 → r ≤ S.w → |z-S.d| ≤ S.w+S.b → s/32*(r/S.w) ≤ M)

def shearInterior (R Q Θ ν l s q δ : ℝ) (p : ℕ) (C : ℝ) : Prop :=
  ∀ (S : Cell) (F : Flux S) (k θ ζ : ℝ) (v : Flow S), S.R = R → S.Q = Q → S.p = p →
    F.shelteredFlow k θ Θ ν l ζ v → 0 < S.m → S.m ≤ 1 → 1 ≤ S.m*q^2 → S.b ≤ S.w →
    ∀ H, 0 < H → H ≤ Q → C*(S.a+S.R*ζ) ≤ H →
      let r := √(R*H)
      r ≤ δ*S.w → ∀ z, |z-S.d| ≤ S.w+S.b-δ*S.w → |deriv (sampleLabel S k) z| ≤ r/2 →
        let y := sampleLabel S k z/R
        s*(δ/(64*(p+1)))*(r/S.w) ≤ F.openBand 1 (y-H) (y+H)

def ShearTarget : Prop :=
  ∀ R Q Θ ν l : ℝ, 0 < R → 0 < Q → 0 ≤ Θ → 0 ≤ ν → 0 < l →
    ∃ s C : ℝ, s ∈ Set.Ioc 0 (1/4) ∧ 0 < C ∧ shearUpper R Q Θ ν l s C ∧
      ∀ q : ℝ, 1 ≤ q →
        (∃ C₁ : ℝ, 0 < C₁ ∧ shearLower R Q Θ ν l s q C₁) ∧
        ∀ (δ : ℝ) (p : ℕ), 0 < δ → δ ≤ 1 →
          ∃ C₂ : ℝ, 0 < C₂ ∧ shearInterior R Q Θ ν l s q δ p C₂

end Fusion.Transport
