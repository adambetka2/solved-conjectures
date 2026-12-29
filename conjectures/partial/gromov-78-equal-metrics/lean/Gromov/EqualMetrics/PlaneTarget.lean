module

public import Gromov.EqualMetrics.NormalTarget
public import Gromov.EqualMetrics.FineMaps

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Metric
open scoped Manifold ContDiff

def SmoothDensity (n k q : ℕ) : Prop :=
  ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
  ∀ F : Fin k → M → R q, (∀ a, Continuous (F a)) →
  ∀ ε : M → ℝ, Continuous ε → (∀ x, 0 < ε x) →
    ∃ G : Fin k → M → R q, (∀ a, Immersion n (G a)) ∧
      (∀ a b, EqualMetric (n := n) (G a) (G b)) ∧
      ∀ a x, ‖G a x - F a x‖ < ε x

def SmoothClassification : Prop :=
  ∀ n k q : ℕ, 0 < n → 2 ≤ k → 0 < q → (SmoothDensity n k q ↔ 2*n ≤ q)

def cubeExclusion (n p : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ F G : R n → R (n+p),
    ContDiff ℝ ∞ F → ContDiff ℝ ∞ G →
    (∀ x, Function.Injective (fderiv ℝ F x)) →
    (∀ x, Function.Injective (fderiv ℝ G x)) →
    EqualMetric (n := n) F G →
    ¬ ∀ x ∈ closedBall (0 : R n) 1,
      ‖(fun i : Fin n => F x (Fin.castAdd p i)) - x‖ < ε ∧ ‖G x‖ < ε

def IntermediateExclusion : Prop := ∀ n p : ℕ, 0 < p → p < n → cubeExclusion n p

def PlaneExclusion : Prop :=
  ∀ n p : ℕ, p + 2*p*(p+1) < n → cubeExclusion n p

def SurfaceExclusion : Prop := cubeExclusion 2 1

def RigidCover (F G : R n → R q) : Prop :=
  ∃ S : Finset ((R q →ₗ[ℝ] R q) × R q),
    (∀ A ∈ S, ∀ u, A.1 u ⬝ᵥ A.1 u = u ⬝ᵥ u) ∧
    ∀ x ∈ closedBall (0 : R n) 1, ∃ A ∈ S, G x = A.1 (F x) + A.2

def PieceExclusion : Prop :=
  ∀ n p : ℕ, p < n → ∃ ε : ℝ, 0 < ε ∧ ∀ F G : R n → R (n+p),
    ContDiff ℝ 1 F → ContDiff ℝ 1 G →
    (∀ x, Function.Injective (fderiv ℝ F x)) → RigidCover F G →
    ¬ ∀ x ∈ closedBall (0 : R n) 1,
      ‖(fun i : Fin n => F x (Fin.castAdd p i)) - x‖ < ε ∧ ‖G x‖ < ε

end Gromov.EqualMetrics.Normal
end
