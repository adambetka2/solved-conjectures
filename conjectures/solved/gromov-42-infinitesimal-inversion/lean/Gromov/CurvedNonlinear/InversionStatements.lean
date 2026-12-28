module

public import Gromov.CurvedNonlinear.WhitneyInversion
public import Gromov.Freedom.Threshold
public import Mathlib.Geometry.Manifold.ImmersionDiff

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Gromov.Targets

namespace Gromov.Curved

def ImmersionCase (n q : ℕ) : Prop :=
  ∀ (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N],
    ∀ h : Tensors q N, PseudoMetric h →
      letI := strongWhitney n q M N
      let S := {f : SmoothMaps n q M N | ∀ x, IsDiffImmersionAt 𝓘(ℝ,R n) 𝓘(ℝ,R q) f x}
      ∃ U : Set (SmoothMaps n q M N), IsOpen U ∧ Dense U ∧ U ⊆ S ∧
        IsOpen ((Subtype.val : S → SmoothMaps n q M N) ⁻¹' U) ∧
        Dense ((Subtype.val : S → SmoothMaps n q M N) ⁻¹' U) ∧ DerivativeInversion h U

def GenericImmersions : Prop :=
  ∀ n q, n * (n + 1) / 2 + n ≤ q → ImmersionCase n q

end Gromov.Curved

namespace Gromov.CurvedNonlinear

open Curved

def Deformations (n q : ℕ) {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    (h : Tensors q N) (U : Set (M → N)) : Prop :=
  Generic n q U ∧ Inverts n h U ∧ CurvedLocallyOpen n q h U ∧ CurvedLifts n q h U ∧
  ∀ f ∈ U, (∀ x, IsDiffImmersionAt 𝓘(ℝ,R n) 𝓘(ℝ,R q) f x) ∧
    Freedom.Law n h f ∧ Bendings.Ambient.Splice n h f

def DeformationCase (n q : ℕ) : Prop :=
  ∀ (M N : Type) [Nonempty M] [Nonempty N] [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N],
    ∀ h : Tensors q N, PseudoMetric h → ∃ U : Set (M → N), Deformations n q h U

def SharpThreshold : Prop :=
  ∀ n q, 0 < n →
    (Case42 n q ↔ slots n < q) ∧ (ImmersionCase n q ↔ slots n < q) ∧
    (NonlinearCase42 n q ↔ slots n < q) ∧ (DeformationCase n q ↔ slots n < q)

def EuclideanDeformations : Prop :=
  ∀ (n q : ℕ), slots n < q →
  ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M],
    ∃ U : Set (M → R q), GoodSet n U ∧ Infinitesimal n U ∧ LocallyOpen n U ∧
      Deformations n q (Unification.identityMetric q) U

end Gromov.CurvedNonlinear
end
