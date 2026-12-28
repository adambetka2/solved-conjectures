module

public import Gromov.Targets
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

set_option autoImplicit false
noncomputable section

open Gromov.Targets

namespace Gromov.Controlled

variable {m q : ℕ}

def baseline (m : ℕ) : ℝ := Real.sqrt (3 * m / ((m : ℝ) + 2))

def frequency (A : Fin m → Fin q → ℤ) (x : R m) : R q :=
  fun i => ∑ j, x j * (A j i : ℝ)

def CliffordBound (m q : ℕ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∃ A : Fin m → Fin q → ℤ,
    Function.Injective (frequency A) ∧
    ∀ x, (q : ℝ) * ∑ i, frequency A x i ^ 4 ≤ C ^ 2 * (∑ i, frequency A x i ^ 2) ^ 2

def CliffordLimit (m q : ℕ) (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → CliffordBound m q (C + ε)

def ErrorProfile (Δ : ℕ → ℕ → ℝ) : Prop :=
  (∃ B : ℝ, ∀ m q : ℕ, 2 ≤ m*m → m*m ≤ 2*q → |Δ m q| ≤ B) ∧
  ∀ m q : ℕ, 8*(m*m+m) ≤ q → Δ m q = 0

def SectionTwoA (Δ : ℕ → ℕ → ℝ) : Prop :=
  ErrorProfile Δ ∧
  ∀ m q : ℕ, 2 ≤ m*m → m*m ≤ 2*q → CliffordBound m q (baseline m + Δ m q)

def LimitingTwoA (Δ : ℕ → ℕ → ℝ) : Prop :=
  ErrorProfile Δ ∧
  ∀ m q : ℕ, 2 ≤ m*m → m*m ≤ 2*q → CliffordLimit m q (baseline m + Δ m q)

end Gromov.Controlled
end
