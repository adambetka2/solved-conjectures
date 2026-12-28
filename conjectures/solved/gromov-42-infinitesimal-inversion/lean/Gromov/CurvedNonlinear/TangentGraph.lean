module

public import Gromov.CurvedNonlinear.LiftMetric
public import Gromov.CurvedNonlinear.Deformations

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Set Gromov.Targets CurvedNonlinearAudit Filter Topology

namespace Gromov.Curved

variable {n q : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    {f : M → N} {V : Chart q N → M → R q}

lemma lift_identity (h : R q → Mat q) {X Z : R n → R q} {x : R n}
    (hX : DifferentiableAt ℝ X x) (hZ : DifferentiableAt ℝ Z x) (u v : R n) :
    let F := fun y => (X y, Z y)
    lifted h (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) =
      contract (change h X Z x) u v := by
  dsimp only [lifted]
  rw [hX.fderiv_prodMk hZ,change_eval]
  rfl

variable [IsManifold 𝓘(ℝ,R q) ∞ N]

lemma Along.fiber (hv : Along f V n) {p x : M}
    (hx : f x ∈ (chartAt (R q) (f p)).source) :
    (trivializationAt (R q) (TangentSpace 𝓘(ℝ, R q)) (f p) (tangentGraph f V x)).2 =
      V (achart (R q) (f p)) x := by
  rw [TangentBundle.trivializationAt_apply]
  simp only [modelWithCornersSelf_coe,range_id,fderivWithin_univ,
    OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe_symm,Function.comp_id,Function.id_comp]
  exact (hv.2 (achart (R q) (f x)) (achart (R q) (f p)) x (mem_chart_source _ _) hx).symm

lemma Along.graph_chart (hv : Along f V n) {p x : M}
    (hx : f x ∈ (chartAt (R q) (f p)).source) :
    chartAt (ModelProd (R q) (R q)) (tangentGraph f V p) (tangentGraph f V x) =
      (chartAt (R q) (f p) (f x), V (achart (R q) (f p)) x) :=
  Prod.ext rfl (hv.fiber hx)

omit [IsManifold 𝓘(ℝ,R q) ∞ N] in
private lemma at_base (f : M → N) (p : M) :
    chartAt (R n) p p ∈ domain f (achart (R n) p) (achart (R q) (f p)) := by
  have hp := mem_chart_source (R n) p
  refine ⟨(chartAt (R n) p).map_source hp,?_⟩
  change f ((chartAt (R n) p).symm ((chartAt (R n) p) p)) ∈ (chartAt (R q) (f p)).source
  rw [(chartAt (R n) p).left_inv hp]
  exact mem_chart_source _ _

variable [IsManifold 𝓘(ℝ,R n) ∞ M]

theorem Along.smooth_graph (hv : Along f V n) (hf : Smooth n q f) :
    ContMDiff 𝓘(ℝ, R n) (𝓘(ℝ, R q).prod 𝓘(ℝ, R q)) ∞ (tangentGraph f V) := by
  intro p
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨smooth_iff_contMDiff.mp hf p,?_⟩
  let c := achart (R n) p
  let d := achart (R q) (f p)
  have hp : p ∈ c.val.source := mem_chart_source _ _
  have hx : f p ∈ d.val.source := mem_chart_source _ _
  have h1 := (hv.1 c d).contDiffAt ((domain_isOpen hf.1 c d).mem_nhds (at_base f p))
  have h2 : ContMDiffAt 𝓘(ℝ, R n) 𝓘(ℝ, R n) ∞ c.val p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas c.property) hp
  apply ((contMDiffAt_iff_contDiffAt.mpr h1).comp p h2).congr_of_eventuallyEq
  filter_upwards [c.val.open_source.eventually_mem hp,
    hf.1.continuousAt.eventually (d.val.open_source.eventually_mem hx)] with x hc hd
  change (trivializationAt (R q) (TangentSpace 𝓘(ℝ,R q)) (f p) (tangentGraph f V x)).2 =
    V d (c.val.symm (c.val x))
  rw [c.val.left_inv hc]
  exact hv.fiber hd

theorem Along.immersed_graph (hv : Along f V n) (hf : Smooth n q f) {p : M}
    (hi : IsDiffImmersionAt 𝓘(ℝ, R n) 𝓘(ℝ, R q) f p) :
    IsDiffImmersionAt 𝓘(ℝ, R n) (𝓘(ℝ, R q).prod 𝓘(ℝ, R q)) (tangentGraph f V) p := by
  have hp : ContMDiff (𝓘(ℝ, R q).prod 𝓘(ℝ, R q)) 𝓘(ℝ, R q) ∞
      (fun z : TangentBundle 𝓘(ℝ, R q) N => z.proj) :=
    Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, R q))
  exact IsDiffImmersionAt.of_comp ((hv.smooth_graph hf p).mdifferentiableAt (by simp))
    ((hp _).mdifferentiableAt (by simp)) hi

lemma Along.graph_derivative (hv : Along f V n) (hf : Smooth n q f) (p : M)
    (u : TangentSpace 𝓘(ℝ, R n) p) :
    let c := achart (R n) p
    let d := achart (R q) (f p)
    let F := tangentGraph f V
    let J := 𝓘(ℝ, R q).prod 𝓘(ℝ, R q)
    let Y := fun x => (inCharts f c d x, V d (c.val.symm x))
    tangentSpaceCastModel J (F p) (mfderiv 𝓘(ℝ, R n) J F p u) =
      fderiv ℝ Y (c.val p) (tangentSpaceCastModel 𝓘(ℝ, R n) p u) := by
  intro c d F J Y
  have he : writtenInExtChartAt 𝓘(ℝ, R n) J p F =ᶠ[𝓝 (c.val p)] Y := by
    filter_upwards [(domain_isOpen hf.1 c d).eventually_mem (at_base f p)] with x hx
    exact hv.graph_chart (p := p) (x := c.val.symm x) hx.2
  have hd := (hv.smooth_graph hf p).mdifferentiableAt (by simp)
  rw [mfderiv, ite_eq_left hd, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  exact congrArg (fun L : R n →L[ℝ] (R q × R q) =>
    L (tangentSpaceCastModel 𝓘(ℝ, R n) p u)) he.fderiv_eq

theorem Along.graph_pullback (hv : Along f V n) (hf : Smooth n q f)
    {h : Tensors q N} {g : Tensors n M}
    (he : ∀ c d, ∀ x ∈ domain f c d,
      let Y := fun z => (inCharts f c d z, V d (c.val.symm z))
      ∀ u v : R n, lifted (h d) (Y x) (fderiv ℝ Y x u) (fderiv ℝ Y x v) =
        contract (g c x) u v) (p : M) (u v : TangentSpace 𝓘(ℝ, R n) p) :
    let F := tangentGraph f V
    let J := 𝓘(ℝ, R q).prod 𝓘(ℝ, R q)
    completeLift h (F p) (mfderiv 𝓘(ℝ, R n) J F p u)
      (mfderiv 𝓘(ℝ, R n) J F p v) = tensorValue g p u v := by
  let c := achart (R n) p
  let d := achart (R q) (f p)
  let Y := fun z => (inCharts f c d z, V d (c.val.symm z))
  have hy : chartAt (ModelProd (R q) (R q)) (tangentGraph f V p) (tangentGraph f V p) =
      Y (c.val p) := by
    rw [hv.graph_chart (p := p) (x := p) (mem_chart_source _ _)]
    simp only [Y,inCharts,Function.comp_apply,c.val.left_inv (mem_chart_source _ _)]
    rfl
  dsimp only [completeLift,tensorValue]
  rw [hv.graph_derivative hf p u,hv.graph_derivative hf p v,hy]
  exact he c d (c.val p) (at_base f p) _ _

theorem graph_realization : GraphRealization := by
  intro n q hq M N _ _ _ _ _ _ _ _ _ _ _ _ h hh
  obtain ⟨U,hu⟩ := CurvedNonlinear.deformations hq M N h hh
  let X₀ := fun _ : M => Classical.arbitrary N
  have hc : ContMDiff 𝓘(ℝ,R n) 𝓘(ℝ,R q) ∞ X₀ := contMDiff_const
  obtain ⟨w,_⟩ := trivial_curved_window (n := n) (q := q) ⟨X₀,hc⟩
  obtain ⟨f₀,h₀,_⟩ := hu.1.2.2 X₀ (smooth_iff_contMDiff.mpr hc) w
  obtain ⟨a,b,Ω,r,hr,hΩ,H⟩ := hu.2.1
  refine ⟨lift_metric hh,U,a,b,Ω,r,⟨f₀,h₀⟩,hu,hr,hΩ,?_⟩
  intro f hf g hg
  obtain ⟨V,hV,hgV⟩ := H f hf g hg
  have hs := hu.1.1 f hf
  have he (c : Chart n M) (d : Chart q N) (x : R n) (hx : x ∈ domain f c d) :
      let Y := fun z => (inCharts f c d z, V d (c.val.symm z))
      ∀ u v : R n, lifted (h d) (Y x) (fderiv ℝ Y x u) (fderiv ℝ Y x v) =
        contract (g c x) u v := by
    have ho := (domain_isOpen hs.1 c d).mem_nhds hx
    have hX := ((hs.2 c d).contDiffAt ho).differentiableAt (by simp)
    have hZ := ((hV.1 c d).contDiffAt ho).differentiableAt (by simp)
    intro Y u v
    rw [← (hgV c d x hx).1]
    exact lift_identity (h d) hX hZ u v
  refine ⟨V,hV,fun c d x hx => ⟨(hgV c d x hx).2,he c d x hx⟩,
    hV.smooth_graph hs,fun p => ⟨rfl,?_,hV.graph_pullback hs he p⟩⟩
  exact hV.immersed_graph hs ((hu.2.2.2.2 f hf).1 p)

end Gromov.Curved
end
