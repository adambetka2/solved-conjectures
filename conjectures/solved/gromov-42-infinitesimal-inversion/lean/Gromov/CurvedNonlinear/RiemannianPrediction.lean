module

public import Gromov.CurvedNonlinear.ChartForms
public import Gromov.CurvedNonlinear.GenericImmersions

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Set Gromov.Targets Bundle Filter Topology

namespace Gromov.Curved

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    [IsManifold 𝓘(ℝ,R n) ∞ M] {c d : Chart n M} {p : M} {y : R n}
    {a : TangentForm 𝓘(ℝ,R n) M}

lemma chartTensor_smooth (ha : SmoothSymmetric 𝓘(ℝ,R n) M a) (c : Chart n M) :
    ContDiffOn ℝ ∞ (chartTensor a c) c.val.target := by
  intro y hy
  let p := c.val.symm y
  let d := achart (R n) p
  have hx : y ∈ overlap c d := ⟨hy,mem_chart_source _ _⟩
  have hs : ContMDiffAt 𝓘(ℝ,R n) 𝓘(ℝ,R n) ∞ c.val.symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas c.property) hy
  have he := contMDiffAt_iff_contDiffAt.mp ((form_smooth_iff.mp ha.1 p).comp y hs)
  have hl := (change_smooth hx).fderiv_right (m := ∞) (by simp)
  apply ContDiffAt.contDiffWithinAt
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  have hu := hl.clm_apply (contDiffAt_const (c := basisVector i))
  have hv := hl.clm_apply (contDiffAt_const (c := basisVector j))
  apply ((he.clm_apply hu).clm_apply hv).congr_of_eventuallyEq
  filter_upwards [(overlap_open c d).eventually_mem hx] with z hz
  have e := frame_in_chart (a := a) (x := p) (c := c) (c.val.map_target hz.1) hz.2
    (basisVector i) (basisVector j)
  dsimp only at e
  rw [c.val.right_inv hz.1] at e
  exact e

theorem SmoothSymmetric.chart (ha : SmoothSymmetric 𝓘(ℝ,R n) M a) :
    SmoothTensor (chartTensor a) := by
  refine ⟨chartTensor_smooth ha,fun _ _ _ _ _ => ha.2 _ _ _,?_⟩
  intro c d y hy hd i j
  let p := c.val.symm y
  have hc : p ∈ c.val.source := c.val.map_target hy
  let L := fderiv ℝ (changeCoord c d) y
  have hv (u : R n) : frameVector d p (L u) = frameVector c p u := by
    have e := frameVector_change hc hd u
    rw [show c.val p = y from c.val.right_inv hy] at e
    exact e
  change a p (frameVector c p (basisVector i)) (frameVector c p (basisVector j)) = _
  rw [← hv,← hv,← chartTensor_eval a hd]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  dsimp only [J,L,changeCoord,p]
  ring

theorem SmoothSymmetric.pseudo (ha : SmoothSymmetric 𝓘(ℝ,R n) M a)
    (hn : FiberNondegenerate 𝓘(ℝ,R n) M a) : PseudoMetric (chartTensor a) := by
  refine ⟨ha.chart,?_⟩
  intro c y hy u hu
  let p := c.val.symm y
  have hc : p ∈ c.val.source := c.val.map_target hy
  obtain ⟨hi,hs⟩ := frameVector_bijective hc
  apply hi
  have h0 : frameVector c p 0 = 0 := by simp [frameVector]
  rw [h0]
  apply hn
  intro v
  obtain ⟨w,rfl⟩ := hs v
  rw [← chartTensor_eval a hc,show c.val p = y from c.val.right_inv hy]
  exact hu w

theorem riemannian_prediction : RiemannianPrediction := by
  intro n q hq M N _ _ _ _ _ _ _ _ _ _ h
  have hh : SmoothSymmetric 𝓘(ℝ,R q) N h.inner := ⟨h.contMDiff,h.symm⟩
  have hn : FiberNondegenerate 𝓘(ℝ,R q) N h.inner :=
    fun p u hu => Classical.byContradiction fun ht => (h.pos p u ht).ne' (hu u)
  exact ⟨tensorValue_chartTensor h.inner,fun g hg => ⟨hg.chart,tensorValue_chartTensor g⟩,
    generic_immersions n q hq M N _ (hh.pseudo hn)⟩

end Gromov.Curved
end
