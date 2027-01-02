module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Gromov.Targets
public import HigherOrderPDE.Defs.Common
public import WeightedPullbacks.Statement

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold BigOperators Matrix.Norms.Elementwise
open Gromov.Targets HigherOrderPDE Wave3.Pullbacks

namespace ConformalDecomposition

def Used {a d : ℕ} (c : Assignment a d) : Prop :=
  ∀ i : Fin a, ∃ r : Fin d, c r = some i

def GroupMin {a d : ℕ} (c : Assignment a d) (m : ℕ) : Prop :=
  ∀ i : Fin a, m ≤ (Finset.univ.filter (fun r : Fin d => c r = some i)).card

def conformalAssignment (n p : ℕ) : Assignment p (p * n) :=
  fun r => some ⟨r.val / n, Nat.div_lt_of_lt_mul (r.isLt.trans_eq (Nat.mul_comm p n))⟩

def partialDeriv {n : ℕ} (f : R n → ℝ) (i : Fin n) (x : R n) : ℝ :=
  fderiv ℝ f x (basisVector i)

def jacobianMat {n q : ℕ} (f : R n → R q) (x : R n) : Matrix (Fin q) (Fin n) ℝ :=
  Matrix.of fun r i => partialDeriv (fun y => f y r) i x

def pullbackMat {n q : ℕ} (f : R n → R q) (x : R n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    ∑ r : Fin q, partialDeriv (fun y => f y r) i x * partialDeriv (fun y => f y r) j x

def IsConformallyFlatOn {n : ℕ} (O : Set (R n))
    (g : R n → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (ψ : R n → ℝ) (f : R n → R n),
    ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ f ∧
    (∀ x ∈ O, 0 < ψ x) ∧
    (∀ x ∈ O, (jacobianMat f x).det ≠ 0) ∧
    ∀ x ∈ O, g x = (ψ x) ^ 2 • pullbackMat f x

def weightedPullbackMat {n a d : ℕ} (c : Assignment a d)
    (w : R n → R a) (z : R n → R d) (x : R n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    ∑ r : Fin d,
      (match c r with | none => (1 : ℝ) | some a₀ => (w x a₀) ^ 2) *
      (partialDeriv (fun y => z y r) i x * partialDeriv (fun y => z y r) j x)

def expWeightedMetric {n a d : ℕ} (c : Assignment a d)
    {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (X : M → R (a + d)) : Tensors n M :=
  fun ch x i j =>
    ∑ r : Fin d,
      (match c r with
        | none => (1 : ℝ)
        | some a₀ => Real.exp (2 * localMap X ch x (Fin.castAdd d a₀))) *
      (partialMap X ch x i (Fin.natAdd a r) * partialMap X ch x j (Fin.natAdd a r))

def expWeightedLinearized {n a d : ℕ} (c : Assignment a d)
    {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (X Y : M → R (a + d)) : Tensors n M :=
  fun ch x i j =>
    ∑ r : Fin d,
      (match c r with
        | none => (1 : ℝ)
        | some a₀ => Real.exp (2 * localMap X ch x (Fin.castAdd d a₀))) *
      ((match c r with
        | none => (0 : ℝ)
        | some a₀ =>
          2 * localMap Y ch x (Fin.castAdd d a₀) *
            (partialMap X ch x i (Fin.natAdd a r) * partialMap X ch x j (Fin.natAdd a r))) +
        (partialMap X ch x i (Fin.natAdd a r) * partialMap Y ch x j (Fin.natAdd a r) +
         partialMap X ch x j (Fin.natAdd a r) * partialMap Y ch x i (Fin.natAdd a r)))

def StrongGenericManifold (n q : ℕ)
    {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (U : Set (M → R q)) : Prop :=
  (∀ X ∈ U, SmoothMap n X) ∧
  (∀ X ∈ U, ∃ w : Window n M, ∀ Y, SmoothMap n Y →
    Close w (localMap X) (localMap Y) → Y ∈ U) ∧
  ∀ X, SmoothMap n X → ∀ w : Window n M, ∃ Y ∈ U, Close w (localMap X) (localMap Y)

def WeightedInfinitesimal {n a d : ℕ} (c : Assignment a d)
    {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (U : Set (M → R (a + d))) : Prop :=
  ∃ (k b : ℕ) (Ω : Chart n M → Set (Inputs n (a + d) k))
    (r : Chart n M → Rule n (a + d) k b),
    (∀ ch, IsOpen (Ω ch) ∧ ContDiffOn ℝ ∞ (r ch) (Ω ch)) ∧
    (∀ X ∈ U, ∀ ch, ∀ x ∈ ch.val.target, (x, jet k (localMap X ch) x) ∈ Ω ch) ∧
    ∀ X ∈ U, ∀ h : Tensors n M, SmoothTensor h →
      ∃ Y : M → R (a + d), SmoothMap n Y ∧ same (expWeightedLinearized c X Y) h ∧
        ∀ ch, ∀ x ∈ ch.val.target,
          localMap Y ch x = r ch (x, jet k (localMap X ch) x) (jet b (h ch) x)

def WeightedLocallyOpen {n a d : ℕ} (c : Assignment a d)
    {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (U : Set (M → R (a + d))) : Prop :=
  ∀ X ∈ U, ∀ v : Window n M, ∃ w : Window n M, ∀ h : Tensors n M,
    SmoothTensor h → Close w (expWeightedMetric c X) h →
    ∃ Y ∈ U, Close v (localMap X) (localMap Y) ∧ same (expWeightedMetric c Y) h

def ThreeDimTwoConformallyFlat : Prop :=
  ∀ (g : R 3 → Matrix (Fin 3) (Fin 3) ℝ) (x₀ : R 3),
    ContDiff ℝ ∞ g → (∀ x, (g x).IsSymm) → (g x₀).PosDef →
    ∃ O : Set (R 3), IsOpen O ∧ x₀ ∈ O ∧
      ∃ g₀ g₁ : R 3 → Matrix (Fin 3) (Fin 3) ℝ,
        IsConformallyFlatOn O g₀ ∧ IsConformallyFlatOn O g₁ ∧
        ∀ x ∈ O, g x = g₀ x + g₁ x

def UniversalLocalConformallyFlat : Prop :=
  ∀ (n p : ℕ), 2 ≤ n → symDim n 2 + n ≤ p * (n + 1) →
    ∀ (g : R n → Matrix (Fin n) (Fin n) ℝ) (x₀ : R n),
      ContDiff ℝ ∞ g → (∀ x, (g x).IsSymm) → (g x₀).PosDef →
      ∃ O : Set (R n), IsOpen O ∧ x₀ ∈ O ∧
        ∃ gs : Fin p → R n → Matrix (Fin n) (Fin n) ℝ,
          (∀ ν, IsConformallyFlatOn O (gs ν)) ∧
          ∀ x ∈ O, g x = ∑ ν, gs ν x

def UniversalLocalWeightedPullbacks : Prop :=
  ∀ (n a d : ℕ) (c : Assignment a d), 1 ≤ n → Used c → symDim n 2 + n ≤ a + d →
    ∀ (g : R n → Matrix (Fin n) (Fin n) ℝ) (x₀ : R n),
      ContDiff ℝ ∞ g → (∀ x, (g x).IsSymm) → (g x₀).PosDef →
      ∃ O : Set (R n), IsOpen O ∧ x₀ ∈ O ∧
        ∃ (w : R n → R a) (z : R n → R d),
          ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ z ∧
          (∀ x ∈ O, ∀ i, 0 < w x i) ∧
          ∀ x ∈ O, g x = weightedPullbackMat c w z x

def UniversalLocalGroupedPullbacks : Prop :=
  ∀ (n p : ℕ) (q : Fin p → ℕ), 1 ≤ n → (∀ ν, 1 ≤ q ν) →
    symDim n 2 + n ≤ ∑ ν, (q ν + 1) →
    ∀ (g : R n → Matrix (Fin n) (Fin n) ℝ) (x₀ : R n),
      ContDiff ℝ ∞ g → (∀ x, (g x).IsSymm) → (g x₀).PosDef →
      ∃ O : Set (R n), IsOpen O ∧ x₀ ∈ O ∧
        ∃ (ψ : Fin p → R n → ℝ) (f : ∀ ν, R n → R (q ν)),
          (∀ ν, ContDiff ℝ ∞ (ψ ν)) ∧ (∀ ν, ContDiff ℝ ∞ (f ν)) ∧
          (∀ ν, ∀ x ∈ O, 0 < ψ ν x) ∧
          ∀ x ∈ O, g x = ∑ ν, (ψ ν x) ^ 2 • pullbackMat (f ν) x

def UniversalLocalNashDecomposition : Prop :=
  ∀ (n q : ℕ), 1 ≤ n → symDim n 2 + n ≤ 2 * q →
    ∀ (g : R n → Matrix (Fin n) (Fin n) ℝ) (x₀ : R n),
      ContDiff ℝ ∞ g → (∀ x, (g x).IsSymm) → (g x₀).PosDef →
      ∃ O : Set (R n), IsOpen O ∧ x₀ ∈ O ∧
        ∃ (ψ φ : Fin q → R n → ℝ),
          (∀ ν, ContDiff ℝ ∞ (ψ ν)) ∧ (∀ ν, ContDiff ℝ ∞ (φ ν)) ∧
          (∀ ν, ∀ x ∈ O, 0 < ψ ν x) ∧
          ∀ x ∈ O, g x = Matrix.of fun i j =>
            ∑ ν, (ψ ν x) ^ 2 * (partialDeriv (φ ν) i x * partialDeriv (φ ν) j x)

def WeightedManifoldOpenness : Prop :=
  ∀ (n a d : ℕ) (c : Assignment a d),
    2 ≤ n → Used c → symDim n 2 < a + d → n < d →
    (GroupMin c 2 ∨ symDim n 2 + 1 < a + d) →
    ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
      ∃ U : Set (M → R (a + d)),
        StrongGenericManifold n (a + d) U ∧
        WeightedInfinitesimal (n := n) c U ∧
        WeightedLocallyOpen (n := n) c U

def ConformallyFlatManifoldOpenness : Prop :=
  ∀ (n p : ℕ), 2 ≤ n → symDim n 2 < p * (n + 1) →
    ∀ (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M],
      ∃ U : Set (M → R (p + p * n)),
        StrongGenericManifold n (p + p * n) U ∧
        WeightedInfinitesimal (n := n) (conformalAssignment n p) U ∧
        WeightedLocallyOpen (n := n) (conformalAssignment n p) U

end ConformalDecomposition
end
