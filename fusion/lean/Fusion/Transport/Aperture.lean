module

public import Fusion.Transport.Normalization

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

variable {S : Cell}

def Coefficients.regular (K : Coefficients S) : Prop :=
  Continuous K.weight ∧ Continuous K.variation ∧ Continuous K.driftX ∧ Continuous K.driftY

def velocity (χ V U : ℝ) : ℝ := (1 + χ) * U + V

def edgeCost (a χ V W H : ℝ) : ℝ := a ^ 2 + W ^ 2 + velocity χ V W * H

def admissible (a χ V U W H : ℝ) (k n : ℕ) : Prop :=
  2 ≤ k ∧ 3 ≤ n ∧
  W ^ 2 + edgeCost a χ V W H / 2 ≤ (n - 1 : ℝ) * a ^ 2 ∧
  8 * n * edgeCost a χ V W H * U ^ 2 ≤
    H ^ 2 * k * ((k - 1 : ℝ) * a ^ 2 - U ^ 2 - 2 * U * velocity χ V U)

def edge (U σ : ℝ) (k : ℕ) (x : ℝ) : ℝ := (U + σ * x) ^ k

def window (C H : ℝ) (n : ℕ) (y : ℝ) : ℝ := max (H ^ 2 - (y - C) ^ 2) 0 ^ n

def through {W : ℝ} (P : FiniteMeasure (Segment W)) (C H : ℝ) : ℝ :=
  (P : Measure (Segment W)).real {y | |y.val - C| < H}

def oriented {W : ℝ} (P N : FiniteMeasure (Segment W)) (σ : ℝ) : FiniteMeasure (Segment W) :=
  if σ = 1 then P else N

def aperture (K : Coefficients S) (U W : ℝ) (x y : ℝ → ℝ)
    (P N : FiniteMeasure (Segment W)) : Prop :=
  ∀ C H : ℝ, 0 < H → |C| + H ≤ W →
    (∃ k n, admissible S.a K.χ K.V U W H k n) ∧
    ∀ k n, admissible S.a K.χ K.V U W H k n → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      S.incident (fun t => edge U σ k (x t) * window C H n (y t)) ≤
        (2 * U) ^ k * trace (oriented P N σ) (window C H n) ∧
      (2 * U) ^ k * trace (oriented P N σ) (window C H n) ≤
        (2 * U) ^ k * (H ^ 2) ^ n * through (oriented P N σ) C H

def Flux.lit (F : Flux S) : Prop :=
  0 < through F.plus 0 S.Q ∧ 0 < through F.minus 0 S.Q ∧
  0 < through F.high 0 S.R ∧ 0 < through F.low 0 S.R

def ApertureTarget : Prop :=
  ∀ (S : Cell) (K : Coefficients S),
    (K.regular → ∃ F : Flux S, F.steady K) ∧
    (∀ g : ℝ, 0 < g → K.normalized g → K.V = 0 → K.regular) ∧
    ∀ F : Flux S, F.steady K →
      aperture K S.R S.Q id S.sourceY F.plus F.minus ∧
      aperture K S.Q S.R S.sourceY id F.high F.low ∧
      (|S.d| + S.w + S.b < S.R → |S.c| + |S.m| * (S.w + S.b) < S.Q → F.lit)

end Fusion.Transport
