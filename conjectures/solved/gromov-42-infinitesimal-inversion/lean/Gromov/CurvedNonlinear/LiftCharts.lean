module

public import Gromov.CurvedNonlinear.ChartForms
public import Gromov.CurvedNonlinear.LiftMetric

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Set Gromov.Targets Bundle Filter Topology

namespace Gromov.Curved

variable {q : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ,R q) ∞ N] {h : Tensors q N}

local notation "E" => R q × R q
local notation "I" => 𝓘(ℝ,R q)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ,R q) 𝓘(ℝ,R q)
local notation "H" => ModelProd (R q) (R q)
local notation "TN" => TangentBundle 𝓘(ℝ,R q) N

variable {w z x : TangentBundle 𝓘(ℝ,R q) N}

lemma tangent_chart_change (hw : x ∈ (chartAt H w).source) (hz : x ∈ (chartAt H z).source) :
    chartAt H z x =
      tangentTransition (changeCoord (achart (R q) w.proj) (achart (R q) z.proj))
        (chartAt H w x) := by
  have hw' := (TangentBundle.mem_chart_source_iff x w).mp hw
  have hz' := (TangentBundle.mem_chart_source_iff x z).mp hz
  refine Prod.ext ?_ ?_
  · change chartAt (R q) z.proj x.proj = chartAt (R q) z.proj
      ((chartAt (R q) w.proj).symm (chartAt (R q) w.proj x.proj))
    rw [(chartAt (R q) w.proj).left_inv hw']
  change tangentCoordChange I x.proj z.proj x.proj x.snd =
    fderiv ℝ (changeCoord (achart (R q) w.proj) (achart (R q) z.proj))
      ((achart (R q) w.proj).val x.proj) (tangentCoordChange I x.proj w.proj x.proj x.snd)
  rw [← frame_change]
  exact ((tangentBundleCore I N).coordChange_comp (achart (R q) x.proj)
    (achart (R q) w.proj) (achart (R q) z.proj) x.proj
    ⟨⟨mem_chart_source _ _,hw'⟩,hz'⟩ _).symm

lemma tangent_chart_derivative (hw : x ∈ (chartAt H w).source)
    (hz : x ∈ (chartAt H z).source) :
    tangentCoordChange J w z x =
      fderiv ℝ (tangentTransition (changeCoord (achart (R q) w.proj) (achart (R q) z.proj)))
        (chartAt H w x) := by
  have he : (fun y : E => (chartAt H z ((chartAt H w).symm y) : E)) =ᶠ[𝓝 (chartAt H w x : E)]
      tangentTransition (changeCoord (achart (R q) w.proj) (achart (R q) z.proj)) := by
    have ho := (chartAt H w).symm.isOpen_inter_preimage (chartAt H z).open_source
    have hy : (chartAt H w).symm (chartAt H w x) ∈ (chartAt H z).source := by
      rwa [(chartAt H w).left_inv hw]
    filter_upwards [ho.eventually_mem ⟨(chartAt H w).map_source hw,hy⟩] with y hm
    have h := tangent_chart_change (w := w) (z := z) ((chartAt H w).map_target hm.1) hm.2
    rw [(chartAt H w).right_inv hm.1] at h
    exact h
  have hj : ⇑(J) = (id : E → E) := rfl
  have hs : ⇑(J).symm = (id : E → E) := rfl
  rw [tangentCoordChange_def]
  simp only [extChartAt,OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm,hj,hs,Function.comp_id,Function.id_comp,
    range_id,fderivWithin_univ]
  apply Filter.EventuallyEq.fderiv_eq
  exact he

theorem formInChart_lift {a : TangentForm J TN}
    (ha : ∀ z u v, a z u v = completeLift h z u v) (hh : SmoothTensor h)
    (hw : x ∈ (chartAt H w).source) (u v : E) :
    formInChart J a w x u v =
      lifted (h (achart (R q) w.proj)) (chartAt H w x) u v := by
  let d := achart (R q) w.proj
  let e := achart (R q) x.proj
  have hx : x.proj ∈ d.val.source := (TangentBundle.mem_chart_source_iff x w).mp hw
  have ho : (chartAt H w x).1 ∈ overlap d e := by
    refine ⟨d.val.map_source hx,?_⟩
    change d.val.symm (d.val x.proj) ∈ e.val.source
    rw [d.val.left_inv hx]
    exact mem_chart_source _ _
  rw [formInChart_apply hw]
  dsimp only
  rw [ha]
  simp only [completeLift,ContinuousLinearEquiv.apply_symm_apply]
  have hz := mem_chart_source H x
  rw [tangent_chart_derivative hw hz,tangent_chart_change hw hz]
  exact (lifted_transition (z := chartAt H w x) hh ho u v).symm

end Gromov.Curved
end
