module

public import Gromov.CurvedNonlinear.BundleStatement
public import Gromov.Physics.Core.Geometry
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Covering.Deck

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Bundle Gromov.Curved Gromov.Physics Gromov.Targets Set Topology Filter

namespace FiniteGLR

variable {n : ℕ}

def negativeSquares (n : ℕ) : QuadraticForm ℝ (R n) :=
  QuadraticMap.weightedSumSquares ℝ (fun _ : Fin n => (-1 : ℝ))

abbrev Cl (n : ℕ) := CliffordAlgebra (negativeSquares n)

abbrev cliff {n : ℕ} := CliffordAlgebra.ι (negativeSquares n)

def generator (i : Fin n) : Cl n := cliff (eVec i)

section Modules

variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]

structure SpinModule (G : Type) [Group G] (n : ℕ) (V : Type) [AddCommGroup V]
    [Module ℝ V] where
  act : Representation ℝ G V
  grading : Module.End ℝ V
  c : Fin n → Module.End ℝ V
  grade_sq : ∀ v, grading (grading v) = v
  neg_sq : ∀ i v, c i (c i v) = -v
  skew : ∀ i j, i ≠ j → ∀ v, c i (c j v) = -c j (c i v)
  odd : ∀ i v, grading (c i v) = -c i (grading v)
  act_grade : ∀ g v, act g (grading v) = grading (act g v)
  act_cliff : ∀ g i v, act g (c i v) = c i (act g v)

def ExtraGenerator (ρ : Representation ℝ G V) (ε : Module.End ℝ V)
    (c : Fin n → Module.End ℝ V) : Prop :=
  ∃ J : Module.End ℝ V, (∀ v, J (J v) = -v) ∧ (∀ v, J (ε v) = -ε (J v)) ∧
    (∀ i v, J (c i v) = -c i (J v)) ∧ (∀ g v, J (ρ g v) = ρ g (J v))

def SpinModule.Extends (A : SpinModule G n V) : Prop :=
  ExtraGenerator A.act A.grading A.c

def SpinModule.SumExtends (A : SpinModule G n V) (B : SpinModule G n W) : Prop :=
  ExtraGenerator (A.act.prod B.act) (A.grading.prodMap B.grading)
    (fun i => (A.c i).prodMap (B.c i))

def SpinModule.IndexZero (A : SpinModule G n V) : Prop :=
  ∃ (l : ℕ) (B : SpinModule G n (R l)), B.Extends ∧ A.SumExtends B

end Modules

section Geometry

variable {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M]

abbrev Metric (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M]
    [IsManifold 𝓘(ℝ,R n) ∞ M] :=
  ContMDiffRiemannianMetric 𝓘(ℝ,R n) ∞ (R n) (fun p : M => TangentSpace 𝓘(ℝ,R n) p)

def AdmitsPSC (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (R n) M]
    [IsManifold 𝓘(ℝ,R n) ∞ M] : Prop :=
  ∃ g : Metric n M, ∀ c : Chart n M, ∀ x ∈ c.val.target,
    0 < scalarCurvature (chartTensor g.inner c) x

structure SpinAtlas (g : Metric n M) where
  Patch : Type
  domain : Patch → Set M
  chart : Patch → Chart n M
  cover : ∀ p : M, ∃ i, p ∈ domain i
  isOpen : ∀ i, IsOpen (domain i)
  inside : ∀ i, domain i ⊆ (chart i).val.source
  frame : Patch → R n → R n ≃ₗ[ℝ] R n
  smooth : ∀ i p, p ∈ domain i → ∀ v,
    ContDiffAt ℝ ∞ (fun x => frame i x v) ((chart i).val p)
  orthonormal : ∀ i p, p ∈ domain i → ∀ v w,
    let E := fun u => frameVector (chart i) p (frame i ((chart i).val p) u)
    g.inner p (E v) (E w) = ∑ a, v a * w a
  lift : Patch → Patch → M → spinGroup (negativeSquares n)
  smooth_lift : ∀ i j p, p ∈ domain i → p ∈ domain j → ∀ L : Cl n →ₗ[ℝ] ℝ,
    ContDiffAt ℝ ∞ (fun x => L (lift i j ((chart i).val.symm x))) ((chart i).val p)
  cocycle : ∀ i j k p, p ∈ domain i → p ∈ domain j → p ∈ domain k →
    lift i j p * lift j k p = lift i k p
  rotation : ∀ i j p, p ∈ domain i → p ∈ domain j → ∀ v w,
    frameVector (chart i) p (frame i ((chart i).val p) v) =
      frameVector (chart j) p (frame j ((chart j).val p) w) ↔
      cliff v * (lift i j p : Cl n) = (lift i j p : Cl n) * cliff w

variable {g : Metric n M} (S : SpinAtlas g)

def SpinAtlas.connection (i : S.Patch) (x : R n) (a b d : Fin n) : ℝ :=
  let E := fun j y => S.frame i y (eVec j)
  let m := chartTensor g.inner (S.chart i)
  ∑ r, ∑ s, ∑ t, E a x r * m x s t * E d x t *
    (pderiv r (fun y => E b y s) x + ∑ l, christoffel m x s r l * E b x l)

def SpinAtlas.spinTerm (i : S.Patch) (x : R n) (a : Fin n) : Cl n :=
  (1 / 4 : ℝ) • ∑ b, ∑ d, S.connection i x a b d • (generator b * generator d)

def SpinAtlas.DiracZeroAt (i : S.Patch) (u : R n → Cl n) (x : R n) : Prop :=
  (∀ L : Cl n →ₗ[ℝ] ℝ, ContDiffAt ℝ ∞ (L ∘ u) x) ∧
  ∀ L : Cl n →ₗ[ℝ] ℝ,
    (∑ a : Fin n, (fderiv ℝ (fun y => L (generator a * u y)) x (S.frame i x (eVec a)) +
      L (generator a * (S.spinTerm i x a * u x)))) = 0

variable {X : Type} [TopologicalSpace X] (proj : X → M)

def SpinAtlas.Harmonic (u : S.Patch → X → Cl n) : Prop :=
  (∀ i z, proj z ∉ S.domain i → u i z = 0) ∧
  (∀ i j z, proj z ∈ S.domain i → proj z ∈ S.domain j →
    u i z = (S.lift i j (proj z) : Cl n) * u j z) ∧
  ∀ i z, proj z ∈ S.domain i →
    let x := (S.chart i).val (proj z)
    ∀ σ : R n → X, σ x = z → ContinuousAt σ x →
      (∀ᶠ y in 𝓝 x, proj (σ y) = (S.chart i).val.symm y) →
        S.DiracZeroAt i (u i ∘ σ) x

variable {G : Type} [Group G]

def SpinAtlas.KernelModel (e : G ≃* deck proj) {k : ℕ} (A : SpinModule G n (R k))
    (Φ : R k →ₗ[ℝ] (S.Patch → X → Cl n)) : Prop :=
  Function.Injective Φ ∧ (∀ u, S.Harmonic proj u ↔ u ∈ LinearMap.range Φ) ∧
  (∀ a v i z, Φ (A.act a v) i z = Φ v i ((e a)⁻¹ • z)) ∧
  (∀ v i z, Φ (A.grading v) i z = CliffordAlgebra.involute (Φ v i z)) ∧
  (∀ b v i z, Φ (A.c b v) i z = Φ v i z * generator b)

def SpinAtlas.RosenbergZero (e : G ≃* deck proj) : Prop :=
  ∃ (k : ℕ) (A : SpinModule G n (R k)) (Φ : R k →ₗ[ℝ] (S.Patch → X → Cl n)),
    S.KernelModel proj e A Φ ∧ A.IndexZero

end Geometry

def Conjecture : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (n : ℕ), 5 ≤ n →
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (R n) M]
    [IsManifold 𝓘(ℝ,R n) ∞ M] (g : Metric n M) (S : SpinAtlas g)
    (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] (proj : X → M),
    Function.Surjective proj → IsCoveringMap proj → ∀ e : G ≃* deck proj,
      AdmitsPSC n M ↔ S.RosenbergZero proj e

end FiniteGLR
end
