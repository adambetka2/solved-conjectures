module

public import Gromov.EqualMetrics.BallImage

@[expose] public section
noncomputable section
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Metric
open scoped ContDiff

def inclusion {n : ℕ} (x : R n) : R (n+1) := Fin.snoc x 0

def HypersurfaceObstruction : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ ε : ℝ, 0 < ε ∧
    ∀ F G : R n → R (n+1), ContDiff ℝ 2 F → ContDiff ℝ 2 G →
    (∀ x, Function.Injective (fderiv ℝ F x)) →
    (∀ x, Function.Injective (fderiv ℝ G x)) →
    EqualMetric (n := n) F G →
    ¬ ∀ x ∈ closedBall (0 : R n) 1, ‖F x - inclusion x‖ < ε ∧ ‖G x‖ < ε

def SmoothObstruction : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ ε : ℝ, 0 < ε ∧
    ¬ C0ApproxEqualMetricImmOn (n := n) (closedBall (0 : R n) 1)
      inclusion (fun _ => 0) ε

end Gromov.EqualMetrics.Normal
end
