module

public import Gromov.EqualMetrics.PlaneTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Metric

def RadicalExclusion : Prop :=
  ∀ n p : ℕ, p*(p+2) < n → cubeExclusion n p

def RadicalTuples : Prop :=
  ∀ n p k : ℕ, p*(p+2) < n → 2 ≤ k → ¬ SmoothDensity n k (n+p)

def JetAgreement (F G : R n → R q) : Prop :=
  ∀ x ∈ closedBall (0 : R n) 1, ∃ A : R q →ₗ[ℝ] R q,
    (∀ u, A u ⬝ᵥ A u = u ⬝ᵥ u) ∧ (∀ v, A (fderiv ℝ F x v) = fderiv ℝ G x v) ∧
    ∀ v w, A (fderiv ℝ (fderiv ℝ F) x v w) = fderiv ℝ (fderiv ℝ G) x v w

def JetExclusion : Prop :=
  ∀ n p : ℕ, p < n → ∃ ε : ℝ, 0 < ε ∧ ∀ F G : R n → R (n+p),
    ContDiff ℝ ∞ F → ContDiff ℝ ∞ G →
    (∀ x, Function.Injective (fderiv ℝ F x)) →
    (∀ x, Function.Injective (fderiv ℝ G x)) → EqualMetric (n := n) F G →
    JetAgreement F G →
    ¬ ∀ x ∈ closedBall (0 : R n) 1,
      ‖(fun i : Fin n => F x (Fin.castAdd p i)) - x‖ < ε ∧ ‖G x‖ < ε

end Gromov.EqualMetrics.Normal
end
