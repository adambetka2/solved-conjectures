module

public import ControlledCurvature.TangentLaws
public import ControlledCurvature.HorizontalRays

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

namespace Obstruction

variable {A : Set Space} {d : Space → ℝ} {x v w : Space}

structure Patch (A : Set Space) (d : Space → ℝ) (x : Space) : Prop where
  smooth : ContDiffAt ℝ 2 d x
  regular : fderiv ℝ d x ≠ 0
  tangent : TangentLaw d x
  ruled : RuledAt contactMetric A x
  defining : ∀ᶠ y in 𝓝 x, y ∈ A → d y = 0

def Patches (A : Set Space) (d : Space → ℝ) (x : Space) : Prop :=
  x ∈ A ∧ ∀ᶠ y in 𝓝 x, y ∈ A → Patch A d y

lemma patch_of_hypersurface (h : Hypersurface contactMetric A x) :
    ∃ d, Patches A d x := by
  obtain ⟨hx,hr,d,hd,hb,hz⟩ := h
  refine ⟨d,hx,?_⟩
  filter_upwards [tangent_near hd hb hr hz,hr,eventually_eventually_nhds.mpr hz] with y ht hy he
  intro ha
  obtain ⟨hs,hn,hl⟩ := ht ha
  exact ⟨hs,hn,hl,hy ha,he⟩

lemma Patches.here (h : Patches A d x) : Patch A d x := h.2.self_of_nhds h.1

lemma Patches.near (h : Patches A d x) : ∀ᶠ y in 𝓝 x, y ∈ A → Patches A d y :=
  (eventually_eventually_nhds.mpr h.2).mono fun _ hh ha => ⟨ha,hh⟩

lemma eta_combo (x w v : Space) (s t : ℝ) :
    eta x (s • w+t • v) = s * eta x w + t * eta x v := by
  simp [eta,tau]
  ring

lemma Patch.strip (h : Patch A d x) (hv : eta x v = 0) (hw : eta x w = 0)
    (hnv : fderiv ℝ d x v = 0) (hnw : fderiv ℝ d x w = 0) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      endpoint x (z.1 • w + z.2 • v) ∈ A ∧ d (endpoint x (z.1 • w + z.2 • v)) = 0 := by
  obtain ⟨p,V,hp,ha⟩ := h.ruled
  have ht := (hp.2.2.2.2.1.contDiffAt (hp.1.mem_nhds hp.2.1)).continuousAt.tendsto
  rw [hp.2.2.2.1] at ht
  have hz : ∀ᶠ u in 𝓝 (0:Plane), d (p u) = 0 := ha.mp (ht.eventually h.defining)
  have he := (slice_law h.smooth h.regular hp hz).2
  obtain ⟨a,hs⟩ := he _ hnw
  obtain ⟨b,ht'⟩ := he _ hnv
  let L : ℝ × ℝ → Plane := fun z => z.1 • a + z.2 • b
  have hc : Continuous L := by unfold L; fun_prop
  have hl : Tendsto L (𝓝 0) (𝓝 0) := by simpa [L] using (hc.tendsto (0:ℝ × ℝ))
  filter_upwards [hl.eventually ha,hl.eventually hz,hl.eventually
    (hp.1.eventually_mem hp.2.1)] with z hm hd hV
  have hu : fderiv ℝ p 0 (L z) = z.1 • w + z.2 • v := by
    simp only [L,map_add,map_smul,hs,ht']
  have heq : p (L z) = endpoint x (z.1 • w + z.2 • v) := by
    rw [← hu]
    exact horizontal_endpoint hp hV (by simp [hu,eta_combo,hv,hw])
  rw [← heq]
  exact ⟨hm,hd⟩

lemma Patch.offset (h : Patch A d x) (hv : eta x v = 0) (hw : eta x w = 0)
    (hnv : fderiv ℝ d x v = 0) (hnw : fderiv ℝ d x w = 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), endpoint x (s • w) ∈ A ∧
      ∀ᶠ t in 𝓝 (0:ℝ), d (endpoint x (s • w + t • v)) = 0 := by
  obtain ⟨U,hu,W,hw',hs⟩ := mem_nhds_prod_iff.mp (h.strip hv hw hnv hnw)
  filter_upwards [hu] with s hsu
  have he (t : ℝ) (ht : t ∈ W) := hs (show (s,t) ∈ U ×ˢ W from ⟨hsu,ht⟩)
  have ha := (he 0 (mem_of_mem_nhds hw')).1
  simp only [zero_smul,add_zero] at ha
  exact ⟨ha,Eventually.mono hw' (fun t ht => (he t ht).2)⟩

end Obstruction

end Gromov.Controlled
end
