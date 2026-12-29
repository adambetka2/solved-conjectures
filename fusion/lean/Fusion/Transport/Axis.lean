module

public import Fusion.Transport.Resistance

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

def extendedShare (θ R Q σ x y : ℝ) : ℝ :=
  if y = 0 ∧ x ≠ 0 ∧ (σ = 0 ∨ 0 < σ*x) then 1 else share θ R Q σ x y

namespace Cell

variable (S : Cell)

def extended (θ σ : ℝ) : ℝ :=
  S.incident fun x => extendedShare θ S.R S.Q σ x (S.sourceY x)

def scale (β : ℝ) (n : ℕ) : Prop :=
  0 < β ∧ 0 < n ∧ ((β = S.b ∧ n = S.p) ∨ (β = S.w ∧ n = 1))

def region (ξ η r s : ℝ) : Prop :=
  ∀ x, |x-S.d| ≤ S.w+S.b → ξ ≤ |x| ∧ |x|+r ≤ S.R ∧
    η ≤ |S.sourceY x| ∧ |S.sourceY x|+s ≤ S.Q

def lengthCap (θ ξ η : ℝ) : ℝ :=
  log (S.R*S.Q) - log (ξ*η) + θ*S.diameterSq/2

end Cell

def reserve (R Q Θ : ℝ) : ℝ := (1 + Θ*(R^2+Q^2))^2 * (R^2+Q^2) / 4

def axisCost (R Q Θ β : ℝ) (n : ℕ) : ℝ :=
  12 * (log (2*R/β) + 2*n) + 10 + Θ*(R^2+Q^2) + 21*Θ*reserve R Q Θ

def capCost (R Q Θ : ℝ) : ℝ :=
  16 * (secondRatio (1+Θ*(R^2+Q^2)) + 4032) * reserve R Q Θ / Q^2

def axisError (S : Cell) (Θ β : ℝ) (n : ℕ) : ℝ :=
  axisCost S.R S.Q Θ β n / S.N + capCost S.R S.Q Θ / S.N^2

def escapeCost (R Q Θ : ℝ) : ℝ :=
  4*Θ*reserve R Q Θ + 2*reserve R Q Θ/R^2 +
    2*Θ*(1+Θ*(R^2+Q^2))^2*(R+Q)*reserve R Q Θ/R

def escapeFactor (R Q Θ : ℝ) : ℝ :=
  5 + 3*Θ*(1+Θ*(R^2+Q^2))^2*Q^2

def AxisTarget : Prop :=
  (∀ (S : Cell) (θ : ℝ), 0 ≤ θ →
    (∀ σ, branch σ → 0 ≤ S.extended θ σ ∧ S.extended θ σ ≤ 1) ∧
    ∃ (K : Coefficients S) (F : Flux S), K.guided θ ∧ K.V = 0 ∧ F.steady K) ∧
  ∀ (S : Cell) (K : Coefficients S) (F : Flux S) (θ Θ β : ℝ) (n : ℕ),
    0 ≤ θ → θ ≤ Θ → K.guided θ → K.V = 0 → F.steady K → S.scale β n →
    2 ≤ S.N → 4*S.a*S.N^(n+1) ≤ β →
    ∀ σ, branch σ → |F.observed σ - S.extended θ σ| ≤ axisError S Θ β n

def UniformTarget : Prop :=
  ∀ (R Q b w : ℝ) (p : ℕ) (Θ ε : ℝ),
    0 < R → 0 < Q → 0 < b → 0 ≤ w → (0 < p ∨ 0 < w) → 0 ≤ Θ → 0 < ε →
    ∃ A : ℝ, 0 < A ∧
      ∀ (S : Cell) (K : Coefficients S) (F : Flux S) (θ : ℝ),
        S.R = R → S.Q = Q → S.b = b → S.w = w → S.p = p → S.a ≤ A →
        0 ≤ θ → θ ≤ Θ → K.guided θ → K.V = 0 → F.steady K →
        ∀ σ, branch σ → |F.observed σ - S.extended θ σ| ≤ ε

def EscapeTarget : Prop :=
  ∀ (S : Cell) (K : Coefficients S) (F : Flux S) (θ Θ β : ℝ) (n : ℕ),
    0 ≤ θ → θ ≤ Θ → K.guided θ → K.V = 0 → F.steady K → S.scale β n →
    2 ≤ S.N → 4*S.a*S.N^(n+1) ≤ β → S.m = 0 → S.c = 0 →
    S.extended θ 0 = 1 ∧ ∀ r : ℝ, 0 < r → |S.d|+S.w+S.b+r ≤ S.R →
      S.a ≤ S.R → S.Q/S.R ≤ S.N → 4*S.R*escapeCost S.R S.Q Θ ≤ S.N*r →
      r / (4*S.R*escapeFactor S.R S.Q Θ*S.N) ≤ F.escape ∧ F.escape ≤ axisError S Θ β n

def InteriorTarget : Prop :=
  ∀ (S : Cell) (K : Coefficients S) (F : Flux S) (θ ξ η r s ρ : ℝ),
    0 ≤ θ → K.guided θ → F.steady K → 0 < ξ → 0 < η → 0 < r → 0 < s →
    S.region ξ η r s → 0 < ρ → ρ ≤ S.R*S.Q → 2*ρ ≤ ξ*η → 2*ρ ≤ r*S.Q →
    (s/S.Q) / S.lengthCap θ ξ η ≤ F.observed 0 + F.cost θ K.V ρ ∧
    (r/S.R) / S.lengthCap θ ξ η ≤ F.escape + F.cost θ K.V ρ

end Fusion.Transport
