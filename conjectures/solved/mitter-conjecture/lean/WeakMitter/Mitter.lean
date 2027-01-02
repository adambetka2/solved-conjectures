module

public import WeakMitter.Statement

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff

namespace WeakMitter

def MitterConjecture : Prop :=
  ∀ (n m : ℕ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (h : Fin m → (Fin n → ℝ) → ℝ) (hh : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (h j)),
    Module.Finite ℝ (estimationAlgebra f hf h hh) →
    ∀ (g : (Fin n → ℝ) → ℝ) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g),
      mulOp g hg ∈ estimationAlgebra f hf h hh → IsAffine g

end WeakMitter
