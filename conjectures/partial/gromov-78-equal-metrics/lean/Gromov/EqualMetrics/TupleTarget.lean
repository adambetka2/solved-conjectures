module

public import Gromov.EqualMetrics.NormalTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

def TupleObstruction : Prop :=
  ∀ n k : ℕ, 3 ≤ n → 2 ≤ k → ∀ r : ℕ∞ω, 2 ≤ r → r ≤ ∞ →
    ∃ f : Fin k → R n → R (n+1), (∀ a, Continuous (f a)) ∧
    ∃ K : Set (R n), IsCompact K ∧ ∃ ε : ℝ, 0 < ε ∧
      ¬ ∃ g : Fin k → R n → R (n+1),
        (∀ a, ContDiff ℝ r (g a)) ∧
        (∀ a x, Function.Injective (fderiv ℝ (g a) x)) ∧
        (∀ a b, EqualMetric (n := n) (g a) (g b)) ∧
        ∀ a, ∀ x ∈ K, ‖g a x - f a x‖ < ε

end Gromov.EqualMetrics.Normal
end
