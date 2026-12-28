module

public import ControlledCurvature.Statement
public import Gromov.LocalDecomp.Torus
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

open Gromov.LocalDecomp Gromov.LocalDecomp.Torus Gromov.LocalDecomp.Decomp75
open Gromov.Curved Gromov.CurvedNonlinear

def coordinates (q : ℕ) : Eucl q ≃L[ℝ] R q :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q => ℝ)

def chart (q : ℕ) := (coordinates q).toHomeomorph.toOpenPartialHomeomorph

namespace CoordinateModels

scoped instance (q : ℕ) : ChartedSpace (R q) (Eucl q) where
  atlas := {chart q}
  chartAt _ := chart q
  mem_chart_source x := mem_univ x
  chart_mem_atlas _ := mem_singleton _

scoped instance (q : ℕ) : IsManifold 𝓘(ℝ, R q) ∞ (Eucl q) where
  compatible := by
    rintro a b ha hb
    have ea : a = chart q := ha
    have eb : b = chart q := hb
    subst a b
    have he : (chart q).symm.trans (chart q) = OpenPartialHomeomorph.refl (R q) := by
      ext z <;> simp [chart]
    rw [he]
    exact StructureGroupoid.id_mem _

end CoordinateModels

open scoped CoordinateModels

def frame (q : ℕ) : Chart q (Eucl q) := ⟨chart q,mem_singleton _⟩

lemma eq_frame {q : ℕ} (d : Chart q (Eucl q)) : d = frame q :=
  Subtype.ext (show d.val = chart q from d.property)

def standard (q : ℕ) : Tensors q (Eucl q) := fun _ _ => flatMetric q

def angular (m : ℕ) : Tensors m (Torus m) := fun _ _ => flatMetric m

lemma flat_contract {m : ℕ} (u v : R m) : contract (flatMetric m) u v = u ⬝ᵥ v := by
  simp [contract,flatMetric,dotProduct]

lemma flat_pair {m : ℕ} (u v : R m) :
    (∑ i, ∑ j, u i * v j * flatMetric m i j) = u ⬝ᵥ v := by
  simp [flatMetric,dotProduct]

lemma flat_gamma {m : ℕ} (x u : R m) : gamma (fun _ => flatMetric m) (x,u) = 0 := by
  ext i
  simp [gamma,koszul,contract]

lemma flat_inner {m : ℕ} (u v : Eucl m) :
    contract (flatMetric m) (coordinates m u) (coordinates m v) = ⟪u,v⟫_ℝ := by
  rw [flat_contract,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  rw [star_trivial]
  rfl

lemma dot_positive {m : ℕ} {v : R m} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hv))

private lemma flat_riemannian {m : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (R m) X]
    (hj : ∀ (c d : Chart m X), ∀ x ∈ c.val.target, c.val.symm x ∈ d.val.source →
      fderiv ℝ (d.val ∘ c.val.symm) x = ContinuousLinearMap.id ℝ (R m)) :
    RiemannianTensor (fun (_ : Chart m X) _ => flatMetric m) := by
  refine ⟨⟨fun _ => contDiffOn_const,fun _ _ _ i j => ?_,?_⟩,?_⟩
  · simp [flatMetric,eq_comm]
  · intro c d x hx hd i j
    simp [J,hj c d x hx hd,basisVector,Pi.single_apply,flatMetric,eq_comm]
  intro c x hx v hv
  rw [flat_pair]
  exact dot_positive hv

theorem angular_metric (m : ℕ) : RiemannianTensor (angular m) := by
  apply flat_riemannian
  rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ x hx hd
  have he := angularChart_transition_local a b x ⟨hx,hd⟩
  rw [show (angularChart b ∘ (angularChart a).symm) =
    ((angularChart a).symm.trans (angularChart b) : R m → R m) from rfl,he.fderiv_eq]
  exact ((hasFDerivAt_id x).add_const _).fderiv

theorem standard_metric (q : ℕ) : RiemannianTensor (standard q) := by
  apply flat_riemannian
  intro c d x hx hd
  rw [eq_frame c,eq_frame d]
  have he : (frame q).val ∘ (frame q).val.symm = id :=
    funext fun y => (coordinates q).apply_symm_apply y
  rw [he,fderiv_id]

theorem standard_distance (q : ℕ) : MatchesDistance (standard q) := by
  intro y
  constructor
  · rw [chartAt_self_eq, OpenPartialHomeomorph.refl_trans]
    rfl
  · intro u v
    exact flat_inner (m := q) u v

lemma constant_short (m q : ℕ) : StrictlyShort (angular m) (standard q) (fun _ => 0) := by
  constructor
  · refine ⟨continuous_const,?_⟩
    intro c d
    change ContDiffOn ℝ ∞ (fun _ : R m => d.val 0) _
    exact contDiffOn_const
  intro c x hx v hv
  have he : pullback (standard q) (fun _ : Torus m => 0) c x = 0 := by
    ext i j
    simp [pullback,induced,inCharts,Function.comp_def,contract]
  rw [he]
  have hp : 0 < v ⬝ᵥ v := dot_positive hv
  simpa [angular,flat_contract,show contract 0 v v = 0 by simp [contract]] using hp

end Gromov.Controlled
end
