module

public import ControlledCurvature.RuledPatch
public import ControlledCurvature.ShiftedRays

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

namespace Obstruction

variable {A : Set Space} {d : Space → ℝ} {x v w : Space}

private lemma offset_law (x u v : Space) (h : Patch A d (endpoint x u))
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), d (endpoint x (u + t • v)) = 0) :
    fderiv ℝ d (endpoint x u) (shifted u v) = 0 ∧
    eta (endpoint x u) (shifted u v) *
      fderiv ℝ d (endpoint x u) (lift (endpoint x u) (turn v)) = 0 := by
  let P := fun t : ℝ => endpoint x (u + t • v)
  have he : P 0 = endpoint x u := by simp [P]
  have hh := level_acceleration (d := d) (P := P) (v := fun t : ℝ => shifted (u+t • v) v)
    (he.symm ▸ h.smooth) (Eventually.of_forall (endpoint_deriv x u v)) (shifted_deriv u v) hf
  simp only [he,zero_smul,add_zero] at hh
  refine ⟨hh.1,?_⟩
  have ha := hh.2
  rw [h.tangent _ hh.1,shifted_connection,map_add,map_neg,map_smul,smul_eq_mul] at ha
  simpa only [add_neg_cancel_right] using ha

lemma Patches.shift (h : Patches A d x) (hv : eta x v = 0) (hw : eta x w = 0)
    (hnv : fderiv ℝ d x v = 0) (hnw : fderiv ℝ d x w = 0) (hsk : skew w v ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      Patches A d (endpoint x (s • w)) ∧ eta (endpoint x (s • w)) (shifted (s • w) v) ≠ 0 ∧
      fderiv ℝ d (endpoint x (s • w)) (shifted (s • w) v) = 0 ∧
      fderiv ℝ d (endpoint x (s • w)) (lift (endpoint x (s • w)) (turn v)) = 0 := by
  have hc : Continuous (fun s : ℝ => endpoint x (s • w)) :=
    endpoint_continuous.comp (continuous_const.prodMk (continuous_id.smul continuous_const))
  have ht := hc.tendsto 0
  simp only [zero_smul,endpoint_zero] at ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ht.eventually h.near),
    mem_nhdsWithin_of_mem_nhds (h.here.offset hv hw hnv hnw)] with s hs he ha
  have hn : eta (endpoint x (s • w)) (shifted (s • w) v) ≠ 0 := by
    rw [eta_shifted,hv,zero_add]
    exact div_ne_zero (mul_ne_zero (ne_of_gt hs) hsk) (by norm_num)
  have hh := offset_law x (s • w) v (he ha.1).here ha.2
  exact ⟨he ha.1,hn,hh.1,(mul_eq_zero.mp hh.2).resolve_left hn⟩

lemma Patches.vertical (h : Patches A d x) : ∀ u, fderiv ℝ d x (lift x u) = 0 := by
  apply vertical_normal
  intro v w hv hw hnv hnw hsk
  have hfn : ContinuousAt (fun y => fderiv ℝ d y (lift y (turn v))) x := by
    have hc := (h.here.smooth.fderiv_right (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).continuousAt
    have hl : Continuous (fun y => lift y (turn v)) :=
      lift_continuous.comp (continuous_id.prodMk (show Continuous (fun _ : Space => turn v) from continuous_const))
    exact hc.clm_apply hl.continuousAt
  have hc : Continuous (fun s : ℝ => endpoint x (s • w)) :=
    endpoint_continuous.comp (continuous_const.prodMk (continuous_id.smul continuous_const))
  have ht := hc.tendsto 0
  simp only [zero_smul,endpoint_zero] at ht
  have he := (h.shift hv hw hnv hnw hsk).mono fun _ hs => hs.2.2.2
  exact tendsto_nhds_unique (hfn.tendsto.comp (ht.mono_left nhdsWithin_le_nhds))
    (tendsto_const_nhds.congr' (EventuallyEq.symm he))

theorem no_contact_hypersurface (A : Set Space) (x : Space) :
    ¬ Hypersurface contactMetric A x := by
  intro hh
  obtain ⟨d,h⟩ := patch_of_hypersurface hh
  let v := lift x (basisVector 0)
  let w := lift x (basisVector 2)
  have hs : skew w v ≠ 0 := by simp [w,v,lift,skew,tau,basisVector]
  obtain ⟨s,hp,hn,hv,_⟩ := (h.shift (eta_lift x (basisVector 0))
    (eta_lift x (basisVector 2)) (h.vertical _) (h.vertical _) hs).exists
  exact hn (normal_axis hp.here.regular hp.vertical _ hv)

theorem no_sign_change {D : Space → ℝ} (hc : Continuous D)
    (hl : ∀ x, ∃ n, Layers contactMetric D n x) {x y : Space} (hx : 0 < D x) (hy : D y < 0) :
    False := by
  obtain ⟨z,hz⟩ := boundary_hypersurface hc hl (boundary_nonempty hc hx hy)
  exact no_contact_hypersurface _ z hz

end Obstruction

end Gromov.Controlled
end
