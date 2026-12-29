module

public import Fusion.Geometry.Registration
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set MeasureTheory Transport

structure Detector where
  n : ℕ
  A : ℝ
  δ : ℝ
  ε : ℝ
  size : 0 < A
  error : δ ∈ Icc 0 A
  noise : ε ∈ Icc 0 1

namespace Detector

variable (J : Detector)

abbrev Channel := Fin (J.n+1)

abbrev Counts := J.Channel → ℝ

def radius : ℝ := (J.A-J.δ)/(J.n+1 : ℝ)

def span : ℝ := J.n * J.radius

def bias : ℝ := J.A - J.span

def allowance : ℝ := J.A - (1-J.ε)*J.span

def index (x : ℝ) : J.Channel :=
  ⟨min J.n ⌊(J.n+1 : ℝ)*(x+J.A-J.δ)/(2*(J.A-J.δ))⌋₊,
    Nat.lt_succ_of_le (min_le_left _ _)⟩

def weight (i : J.Channel) : ℝ := (2*i.val-(J.n:ℝ)) * J.radius

def score (q : J.Counts) : ℝ := ∑ i, J.weight i * q i

def distance (q t : J.Counts) : ℝ := ∑ i, |q i - t i|

def bins {α : Type} [MeasurableSpace α] (μ : FiniteMeasure α) (t : α → ℝ) : J.Counts :=
  fun i => (μ : Measure α).real {z | J.index (t z) = i}

end Detector

def DetectorTarget : Prop :=
  ∀ J : Detector,
    Monotone J.index ∧ Measurable J.index ∧ (∀ i, |J.weight i| ≤ J.span) ∧
    (∀ l t : ℝ, |l| ≤ J.A → |t-l| ≤ J.δ → |J.weight (J.index t)-l| ≤ J.bias) ∧
    ∀ {α : Type} [MeasurableSpace α] (μ : FiniteMeasure α) (l t : α → ℝ),
      Measurable l → Measurable t → (∀ᵐ z ∂(μ : Measure α), |l z| ≤ J.A ∧ |t z-l z| ≤ J.δ) →
      ∀ q : J.Counts,
        let d := J.distance q (J.bins μ t)
        let m := ∫ z, l z ∂(μ : Measure α)
        |J.score q-m| ≤ J.bias*load μ + J.span*d ∧
        (load μ = 1 → d ≤ J.ε → |J.score q-m| ≤ J.allowance)

end Fusion.Geometry
