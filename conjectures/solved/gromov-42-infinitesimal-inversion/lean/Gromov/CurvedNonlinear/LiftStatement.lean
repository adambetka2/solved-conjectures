module

public import Gromov.CurvedNonlinear.InversionStatements
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Gromov.Targets

namespace Gromov.Curved

variable {n q : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]

def lifted (h : R q → Mat q) (y A B : R q × R q) : ℝ :=
  contract (fderiv ℝ h y.1 y.2) A.1 B.1 +
  contract (h y.1) A.2 B.1 + contract (h y.1) A.1 B.2

def tangentTransition (φ : R q → R q) (y : R q × R q) : R q × R q :=
  (φ y.1, fderiv ℝ φ y.1 y.2)

def LiftMetric (h : Tensors q N) : Prop :=
  (∀ d, ContDiffOn ℝ ∞
    (fun w : (R q × R q) × (R q × R q) × (R q × R q) =>
      lifted (h d) w.1 w.2.1 w.2.2) {w | w.1.1 ∈ d.val.target}) ∧
  (∀ d e : Chart q N, ∀ z : R q × R q, z.1 ∈ d.val.target → d.val.symm z.1 ∈ e.val.source →
    let T := tangentTransition (e.val ∘ d.val.symm)
    ∀ A B, lifted (h d) z A B =
      lifted (h e) (T z) (fderiv ℝ T z A) (fderiv ℝ T z B)) ∧
  ∀ d : Chart q N, ∀ z : R q × R q, z.1 ∈ d.val.target →
    ∃ L : (R q × R q) ≃ₗ[ℝ] (R q × R q), ∀ A B,
      lifted (h d) z A B =
        ∑ i, ((L A).1 i * (L B).1 i - (L A).2 i * (L B).2 i)

def tensorValue (g : Tensors n M) (x : M) (u v : TangentSpace 𝓘(ℝ, R n) x) : ℝ :=
  let c := achart (R n) x
  let T := tangentSpaceCastModel 𝓘(ℝ, R n) x
  contract (g c (c.val x)) (T u) (T v)

def completeLift [IsManifold 𝓘(ℝ, R q) ∞ N] (h : Tensors q N) (z : TangentBundle 𝓘(ℝ, R q) N)
    (A B : TangentSpace (𝓘(ℝ, R q).prod 𝓘(ℝ, R q)) z) : ℝ :=
  let d := achart (R q) z.proj
  let T := tangentSpaceCastModel (𝓘(ℝ, R q).prod 𝓘(ℝ, R q)) z
  lifted (h d) (chartAt (ModelProd (R q) (R q)) z z) (T A) (T B)

def tangentGraph (f : M → N) (V : Chart q N → M → R q) (x : M) :
    TangentBundle 𝓘(ℝ, R q) N :=
  ⟨f x, (tangentSpaceCastModel 𝓘(ℝ, R q) (f x)).symm (V (achart (R q) (f x)) x)⟩

def GraphRealization : Prop :=
  ∀ (n q : ℕ), slots n < q →
  ∀ (M N : Type) [Nonempty M] [Nonempty N] [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N],
    ∀ h : Tensors q N, PseudoMetric h → LiftMetric h ∧
    ∃ (U : Set (M → N)) (a b : ℕ)
      (Ω : Chart n M → Chart q N → Set (Inputs n q a))
      (r : Chart n M → Chart q N → Rule n q a b),
      U.Nonempty ∧ CurvedNonlinear.Deformations n q h U ∧
      (∀ c d, IsOpen (Ω c d) ∧ ContDiffOn ℝ ∞ (r c d) (Ω c d)) ∧
      (∀ f ∈ U, ∀ c d, ∀ x ∈ domain f c d, (x,jet a (inCharts f c d) x) ∈ Ω c d) ∧
      ∀ f ∈ U, ∀ g : Tensors n M, SmoothTensor g →
      ∃ V : Chart q N → M → R q, Along f V n ∧
        (∀ c d, ∀ x ∈ domain f c d,
          V d (c.val.symm x) = r c d (x,jet a (inCharts f c d) x) (jet b (g c) x) ∧
          let Y := fun z => (inCharts f c d z, V d (c.val.symm z))
          ∀ u v : R n, lifted (h d) (Y x) (fderiv ℝ Y x u) (fderiv ℝ Y x v) =
            contract (g c x) u v) ∧
        let F := tangentGraph f V
        let J := 𝓘(ℝ, R q).prod 𝓘(ℝ, R q)
        ContMDiff 𝓘(ℝ, R n) J ∞ F ∧
        ∀ x, (F x).proj = f x ∧ IsDiffImmersionAt 𝓘(ℝ, R n) J F x ∧
          ∀ u v : TangentSpace 𝓘(ℝ, R n) x,
            completeLift h (F x) (mfderiv 𝓘(ℝ, R n) J F x u)
              (mfderiv 𝓘(ℝ, R n) J F x v) = tensorValue g x u v

end Gromov.Curved
end
