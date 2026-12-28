module

public import Gromov.CurvedNonlinear.LiftStatement
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Set Gromov.Targets Bundle

namespace Gromov.Curved

section

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]

abbrev TangentForm := ∀ p : M, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ

def SmoothSymmetric [IsManifold I ∞ M] (a : TangentForm I M) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun p => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) p (a p)) ∧
  ∀ p u v, a p u v = a p v u

def FiberNondegenerate (a : TangentForm I M) : Prop :=
  ∀ p u, (∀ v, a p u v = 0) → u = 0

end

variable {n q : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]

def frameVector [IsManifold 𝓘(ℝ,R n) ∞ M] (d : Chart n M) (p : M) (u : R n) :
    TangentSpace 𝓘(ℝ,R n) p :=
  (tangentSpaceCastModel 𝓘(ℝ,R n) p).symm
    ((tangentBundleCore 𝓘(ℝ,R n) M).coordChange d (achart (R n) p) p u)

def chartTensor [IsManifold 𝓘(ℝ,R n) ∞ M] (a : TangentForm 𝓘(ℝ,R n) M) : Tensors n M :=
  fun d y i j =>
    let p := d.val.symm y
    a p (frameVector d p (basisVector i)) (frameVector d p (basisVector j))

def RiemannianPrediction : Prop :=
  ∀ (n q : ℕ), n * (n + 1) / 2 + n ≤ q →
  ∀ (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N],
    ∀ h : ContMDiffRiemannianMetric 𝓘(ℝ,R q) ∞ (R q)
      (fun p : N => TangentSpace 𝓘(ℝ,R q) p),
      letI := strongWhitney n q M N
      let S := {f : SmoothMaps n q M N | ∀ x, IsDiffImmersionAt 𝓘(ℝ,R n) 𝓘(ℝ,R q) f x}
      (∀ p u v, tensorValue (chartTensor h.inner) p u v = h.inner p u v) ∧
      (∀ g : TangentForm 𝓘(ℝ,R n) M, SmoothSymmetric 𝓘(ℝ,R n) M g →
        SmoothTensor (chartTensor g) ∧ ∀ x u v, tensorValue (chartTensor g) x u v = g x u v) ∧
      ∃ U : Set (SmoothMaps n q M N), IsOpen U ∧ Dense U ∧ U ⊆ S ∧
        IsOpen ((Subtype.val : S → SmoothMaps n q M N) ⁻¹' U) ∧
        Dense ((Subtype.val : S → SmoothMaps n q M N) ⁻¹' U) ∧
        DerivativeInversion (chartTensor h.inner) U

def IsCompleteLift [IsManifold 𝓘(ℝ,R q) ∞ N] (h : Tensors q N)
    (a : TangentForm (𝓘(ℝ,R q).prod 𝓘(ℝ,R q)) (TangentBundle 𝓘(ℝ,R q) N)) : Prop :=
  let J := 𝓘(ℝ,R q).prod 𝓘(ℝ,R q)
  SmoothSymmetric J _ a ∧ FiberNondegenerate J _ a ∧
  (∀ z u v, a z u v = completeLift h z u v) ∧
  ∀ z, ∃ L : TangentSpace J z ≃ₗ[ℝ] (R q × R q),
    ∀ u v, a z u v = ∑ i, ((L u).1 i * (L v).1 i - (L u).2 i * (L v).2 i)

def BundleRealization : Prop :=
  ∀ (n q : ℕ), slots n < q →
  ∀ (M N : Type) [Nonempty M] [Nonempty N] [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N],
    ∀ h : TangentForm 𝓘(ℝ,R q) N, SmoothSymmetric 𝓘(ℝ,R q) N h →
    FiberNondegenerate 𝓘(ℝ,R q) N h →
    let J := 𝓘(ℝ,R q).prod 𝓘(ℝ,R q)
    ∃ (a : TangentForm J (TangentBundle 𝓘(ℝ,R q) N)) (U : Set (M → N)),
      IsCompleteLift (chartTensor h) a ∧ U.Nonempty ∧
      CurvedNonlinear.Deformations n q (chartTensor h) U ∧
      ∀ f ∈ U, ∀ g : TangentForm 𝓘(ℝ,R n) M, SmoothSymmetric 𝓘(ℝ,R n) M g →
      ∃ F : M → TangentBundle 𝓘(ℝ,R q) N, ContMDiff 𝓘(ℝ,R n) J ∞ F ∧
        ∀ x, (F x).proj = f x ∧ IsDiffImmersionAt 𝓘(ℝ,R n) J F x ∧
          ∀ u v : TangentSpace 𝓘(ℝ,R n) x,
            a (F x) (mfderiv 𝓘(ℝ,R n) J F x u) (mfderiv 𝓘(ℝ,R n) J F x v) = g x u v

end Gromov.Curved
end
