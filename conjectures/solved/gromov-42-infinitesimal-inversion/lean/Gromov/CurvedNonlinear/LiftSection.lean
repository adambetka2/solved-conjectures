module

public import Gromov.CurvedNonlinear.LiftCharts

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Set Gromov.Targets Bundle Filter Topology

namespace Gromov.Curved

variable {q : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ,R q) ∞ N] {h : Tensors q N}

local notation "E" => R q × R q
local notation "J" => ModelWithCorners.prod 𝓘(ℝ,R q) 𝓘(ℝ,R q)
local notation "H" => ModelProd (R q) (R q)
local notation "TN" => TangentBundle 𝓘(ℝ,R q) N

private def splitPairing (q : ℕ) : (R q × R q) →L[ℝ] (R q × R q) →L[ℝ] ℝ :=
  let B := LinearMap.mk₂ ℝ
    (fun u v : R q × R q => ∑ i, (u.1 i * v.1 i - u.2 i * v.2 i))
    (by
      intro u v w
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
        ring)
    (by
      intro r u v
      rw [smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
        ring)
    (by
      intro u v w
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
        ring)
    (by
      intro r u v
      rw [smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
        ring)
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)

theorem lift_section_smooth {a : TangentForm J TN}
    (ha : ∀ z u v, a z u v = completeLift h z u v) (hh : SmoothTensor h) :
    ContMDiff J ((J).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) p (a p)) := by
  apply form_smooth_of_eval
  intro w u v
  let d := achart (R q) w.proj
  let y : E := extChartAt J w w
  have hy : y.1 ∈ d.val.target := d.val.map_source (mem_chart_source _ _)
  have ho : IsOpen {t : (E) × (E) × (E) | t.1.1 ∈ d.val.target} :=
    d.val.open_target.preimage (continuous_fst.fst)
  have hs := (lifted_smooth hh d).contDiffAt (ho.mem_nhds (x := (y,u,v)) hy)
  have hc : ContMDiffAt J 𝓘(ℝ,E) ∞ (extChartAt J w) w := contMDiffAt_extChartAt
  have he : ContDiffAt ℝ ∞ (fun t : E => lifted (h d) t u v) y :=
    hs.comp y (contDiffAt_id.prodMk contDiffAt_const)
  apply ((contMDiffAt_iff_contDiffAt.mpr he).comp w hc).congr_of_eventuallyEq
  filter_upwards [(chartAt H w).open_source.eventually_mem (mem_chart_source _ _)] with x hx
  exact formInChart_lift ha hh hx u v

theorem lift_section (hh : PseudoMetric h) :
    ∃ a : TangentForm J TN, IsCompleteLift h a := by
  have hs (z : TN) : ∃ L : TangentSpace J z ≃ₗ[ℝ] (E),
      ∀ u v, completeLift h z u v =
        ∑ i, ((L u).1 i * (L v).1 i - (L u).2 i * (L v).2 i) := by
    let d := achart (R q) z.proj
    have hz : (chartAt H z z).1 ∈ d.val.target := d.val.map_source (mem_chart_source _ _)
    obtain ⟨L,hL⟩ := lifted_signature (z := chartAt H z z) hh hz
    exact ⟨(tangentSpaceCastModel J z).toLinearEquiv.trans L,fun u v => hL _ _⟩
  choose L hL using hs
  let inst (z : TN) : IsNormableSpace ℝ (TangentSpace J z) :=
    (tangentSpaceCastModel J z).isNormableSpace
  let a : TangentForm J TN := fun z => (splitPairing q).bilinearComp
    (L z).toContinuousLinearEquiv.toContinuousLinearMap
    (L z).toContinuousLinearEquiv.toContinuousLinearMap
  have ha (z : TN) (u v : TangentSpace J z) : a z u v = completeLift h z u v :=
    (hL z u v).symm
  refine ⟨a,⟨lift_section_smooth ha hh.1,?_⟩,?_,ha,fun z =>
    ⟨L z,fun u v => (ha z u v).trans (hL z u v)⟩⟩
  · intro z u v
    rw [ha,ha,hL,hL]
    exact Finset.sum_congr rfl fun _ _ => by ring
  intro z u hu
  let T := tangentSpaceCastModel J z
  let d := achart (R q) z.proj
  have hz : (chartAt H z z).1 ∈ d.val.target := d.val.map_source (mem_chart_source _ _)
  apply T.injective
  rw [map_zero]
  apply lifted_nondegenerate (z := chartAt H z z) hh hz
  intro B
  obtain ⟨v,rfl⟩ := T.surjective B
  exact (ha z u v).symm.trans (hu v)

end Gromov.Curved
end
