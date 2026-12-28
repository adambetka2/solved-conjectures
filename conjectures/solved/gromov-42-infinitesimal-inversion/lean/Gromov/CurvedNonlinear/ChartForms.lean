module

public import Gromov.CurvedNonlinear.FormCoordinates

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Set Gromov.Targets Bundle Filter Topology

namespace Gromov.Curved

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    [IsManifold 𝓘(ℝ,R n) ∞ M] {c d : Chart n M} {p : M} {y : R n}
    {a : TangentForm 𝓘(ℝ,R n) M}

lemma frame_change (c d : Chart n M) (p : M) :
    (tangentBundleCore 𝓘(ℝ,R n) M).coordChange c d p =
      fderiv ℝ (changeCoord c d) (c.val p) := by
  simp only [tangentBundleCore_coordChange,OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.id_comp,Function.comp_id,range_id,fderivWithin_univ,changeCoord]

lemma frameVector_center (p : M) (u : R n) :
    frameVector (achart (R n) p) p u = (tangentSpaceCastModel 𝓘(ℝ,R n) p).symm u :=
  congrArg _ ((tangentBundleCore 𝓘(ℝ,R n) M).coordChange_self (achart (R n) p)
    p (mem_chart_source _ _) u)

lemma frameVector_change (hc : p ∈ c.val.source) (hd : p ∈ d.val.source) (u : R n) :
    frameVector d p (fderiv ℝ (changeCoord c d) (c.val p) u) = frameVector c p u := by
  rw [← frame_change]
  exact congrArg (tangentSpaceCastModel 𝓘(ℝ,R n) p).symm
    ((tangentBundleCore 𝓘(ℝ,R n) M).coordChange_comp c d (achart (R n) p) p
      ⟨⟨hc,hd⟩,mem_chart_source _ _⟩ u)

lemma frameVector_bijective (hc : p ∈ c.val.source) :
    Function.Bijective (frameVector c p) := by
  let T := tangentSpaceCastModel 𝓘(ℝ,R n) p
  let e := achart (R n) p
  let L := tangentBundleCore 𝓘(ℝ,R n) M
  have he : p ∈ e.val.source := mem_chart_source _ _
  have inv (i j : Chart n M) (hi : p ∈ i.val.source) (hj : p ∈ j.val.source) (u : R n) :
      L.coordChange j i p (L.coordChange i j p u) = u :=
    (L.coordChange_comp i j i p ⟨⟨hi,hj⟩,hi⟩ u).trans (L.coordChange_self i p hi u)
  have hl : Function.Bijective (L.coordChange c e p) :=
    ⟨Function.LeftInverse.injective (inv c e hc he),Function.RightInverse.surjective (inv e c he hc)⟩
  exact T.symm.bijective.comp hl

lemma chartTensor_eval (a : TangentForm 𝓘(ℝ,R n) M) (hc : p ∈ c.val.source) (u v : R n) :
    contract (chartTensor a c (c.val p)) u v = a p (frameVector c p u) (frameVector c p v) := by
  let L := (tangentSpaceCastModel 𝓘(ℝ,R n) p).symm.toContinuousLinearMap.comp
    ((tangentBundleCore 𝓘(ℝ,R n) M).coordChange c (achart (R n) p) p)
  have hmat (i j : Fin n) : chartTensor a c (c.val p) i j =
      a p (L (basisVector i)) (L (basisVector j)) :=
    congrArg (fun x => a x (frameVector c x (basisVector i)) (frameVector c x (basisVector j)))
      (c.val.left_inv hc)
  simp only [contract,hmat]
  change ∑ i, ∑ j, a p (L (basisVector i)) (L (basisVector j)) * u i * v j = a p (L u) (L v)
  let := (tangentSpaceCastModel 𝓘(ℝ,R n) p).isNormableSpace
  let B : R n →L[ℝ] R n →L[ℝ] ℝ := (a p).bilinearComp L L
  change ∑ i, ∑ j, B (basisVector i) (basisVector j) * u i * v j = B.flip v u
  conv_rhs => rw [← basis_sum u,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  change _ = u i • B (basisVector i) v
  conv_rhs => rw [← basis_sum v,map_sum]
  simp only [map_smul,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem tensorValue_chartTensor (a : TangentForm 𝓘(ℝ,R n) M) (p : M)
    (u v : TangentSpace 𝓘(ℝ,R n) p) : tensorValue (chartTensor a) p u v = a p u v := by
  unfold tensorValue
  dsimp only
  rw [chartTensor_eval a (mem_chart_source _ _),frameVector_center,frameVector_center,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]

lemma frame_in_chart (hx : p ∈ c.val.source) {x : M}
    (hy : p ∈ (chartAt (R n) x).source) (u v : R n) :
    a p (frameVector c p u) (frameVector c p v) =
      let L := fderiv ℝ (changeCoord c (achart (R n) x)) (c.val p)
      formInChart 𝓘(ℝ,R n) a x p (L u) (L v) := by
  dsimp only
  rw [formInChart_apply hy]
  exact congrArg₂ (fun l r => a p l r)
    (frameVector_change (d := achart (R n) x) hx hy u).symm
    (frameVector_change (d := achart (R n) x) hx hy v).symm

end Gromov.Curved
end
