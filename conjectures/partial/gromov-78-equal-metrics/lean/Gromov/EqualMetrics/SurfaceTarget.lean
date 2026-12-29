module

public import Gromov.EqualMetrics.UnitNormal

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Metric

def SurfaceCurvature : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ F G : R 2 → R 3,
    ContDiff ℝ ∞ F → ContDiff ℝ ∞ G →
    (∀ x, Function.Injective (fderiv ℝ F x)) →
    (∀ x, Function.Injective (fderiv ℝ G x)) →
    EqualMetric (n := 2) F G →
    (∀ x ∈ closedBall (0 : R 2) 1,
      ‖(fun i : Fin 2 => F x i.castSucc) - x‖ < ε ∧ ‖G x‖ < ε) →
    ∃ x ∈ ball (0 : R 2) 1, Function.Injective (fderiv ℝ (normal G) x)

end Gromov.EqualMetrics.Normal
end
