module

public import Gromov.CurvedNonlinear.BundleStatement
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Geometry.Manifold.VectorBundle.Hom

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Set Gromov.Targets Bundle Filter Topology

namespace Gromov.Curved

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {a : TangentForm I M} {p x : M}

def formInChart (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (a : TangentForm I M) (p x : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
    (fun z : M => TangentSpace I z →L[ℝ] ℝ) p x p x (a x)

theorem formInChart_apply (hx : x ∈ (chartAt H p).source) (u v : E) :
    formInChart I a p x u v =
      let T := tangentSpaceCastModel I x
      let L := tangentCoordChange I p x x
      a x (T.symm (L u)) (T.symm (L v)) := by
  have ht : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := hx
  have hr : x ∈ (trivializationAt ℝ (Trivial M ℝ) p).baseSet := trivial
  unfold formInChart
  rw [inCoordinates_apply_eq₂ ht ht hr]
  rw [← Trivialization.symmL_apply (R := ℝ) _ ht, ← Trivialization.symmL_apply (R := ℝ) _ ht]
  rw [TangentBundle.symmL_trivializationAt_eq_core hx]
  change Trivialization.linearMapAt ℝ (Trivial.trivialization M ℝ) x _ = _
  rw [Trivial.linearMapAt_trivialization]
  rfl

theorem form_smooth_iff :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) p (a p)) ↔
    ∀ p, ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (formInChart I a p) p := by
  constructor
  · intro h p
    exact (contMDiffAt_hom_bundle _ |>.mp (h p)).2
  intro h p
  exact (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id,h p⟩

theorem form_smooth_of_eval [FiniteDimensional ℝ E]
    (ha : ∀ p u v, ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun x => formInChart I a p x u v) p) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) p (a p)) := by
  apply form_smooth_iff.mpr
  intro p
  rw [contMDiffAt_iff_source,contMDiffWithinAt_iff_contDiffWithinAt]
  refine contDiffWithinAt_clm_apply.mpr fun u => contDiffWithinAt_clm_apply.mpr fun v => ?_
  exact contMDiffWithinAt_iff_contDiffWithinAt.mp (contMDiffAt_iff_source.mp (ha p u v))

end Gromov.Curved
end
