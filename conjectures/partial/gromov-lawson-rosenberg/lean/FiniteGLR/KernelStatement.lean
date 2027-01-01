module

public import FiniteGLR.KernelAction

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Gromov.Targets

namespace FiniteGLR

def CompactKernel : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M]
    [IsManifold 𝓘(ℝ,R n) ∞ M] (g : Metric n M) (S : SpinAtlas g)
    (X : Type) [TopologicalSpace X] [CompactSpace X] (proj : X → M),
    IsCoveringMap proj → FiniteDimensional ℝ (S.diracKernel proj)

def OddFiveIndex : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) →
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (R 5) M]
    [IsManifold 𝓘(ℝ,R 5) ∞ M] (g : Metric 5 M) (S : SpinAtlas g)
    (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] (proj : X → M),
    Function.Surjective proj → IsCoveringMap proj → ∀ e : G ≃* deck proj,
      S.RosenbergZero proj e

end FiniteGLR
end
