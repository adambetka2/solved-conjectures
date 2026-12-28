module

public import ControlledCurvature.RadialGeodesics
public import ControlledCurvature.SubfreeBoundary

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

namespace Obstruction

open Module

variable {x : Space} {A : Set Space} {d : Space → ℝ} {p : Plane → Space} {V : Set Plane}

lemma level_acceleration {P v : ℝ → Space} {a : Space}
    (hd : ContDiffAt ℝ 2 d (P 0))
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt P (v t) t)
    (hv : HasDerivAt v a 0) (hz : ∀ᶠ t in 𝓝 (0:ℝ), d (P t) = 0) :
    fderiv ℝ d (P 0) (v 0) = 0 ∧
    fderiv ℝ (fderiv ℝ d) (P 0) (v 0) (v 0) + fderiv ℝ d (P 0) a = 0 := by
  have he : (fun t => fderiv ℝ d (P t) (v t)) =ᶠ[𝓝 (0:ℝ)] 0 := by
    filter_upwards [hf,hf.self_of_nhds.continuousAt.tendsto.eventually
      (hd.eventually (by simp)),eventually_eventually_nhds.mpr hz] with t ht hc hh
    exact ((hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t ht).unique
      ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hh)
  have hc := (hd.fderiv_right (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hh := (hc.hasFDerivAt.comp_hasDerivAt 0 hf.self_of_nhds).clm_apply hv
  exact ⟨he.self_of_nhds, hh.unique ((hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq he)⟩

lemma kernel_range {L : Plane →L[ℝ] Space} {B : Space →L[ℝ] ℝ}
    (hi : Function.Injective L) (hb : B ≠ 0) (h : ∀ u, B (L u) = 0) :
    ∀ v, B v = 0 → ∃ u, L u = v := by
  have he : L.toLinearMap.range ≤ B.toLinearMap.ker := by
    rintro _ ⟨u,rfl⟩
    exact h u
  have hlt : finrank ℝ B.toLinearMap.ker < finrank ℝ Space := by
    by_contra! hle
    have ht : B.toLinearMap.ker = ⊤ :=
      Submodule.eq_of_le_of_finrank_le le_top (by simpa only [finrank_top] using hle)
    apply hb
    apply ContinuousLinearMap.ext
    intro v
    exact (show v ∈ B.toLinearMap.ker by rw [ht]; exact Submodule.mem_top)
  have heq : L.toLinearMap.range = B.toLinearMap.ker := by
    apply Submodule.eq_of_le_of_finrank_le he
    rw [LinearMap.finrank_range_of_inj (f := L.toLinearMap) hi]
    simp only [Space,Plane,R,Module.finrank_pi,Fintype.card_fin] at hlt ⊢
    exact Nat.le_of_lt_succ hlt
  intro v hv
  exact (show v ∈ L.toLinearMap.range from heq.symm ▸ (show v ∈ B.toLinearMap.ker from hv))

def TangentLaw (d : Space → ℝ) (x : Space) : Prop :=
  ∀ v, fderiv ℝ d x v = 0 →
    fderiv ℝ (fderiv ℝ d) x v v = fderiv ℝ d x (connection x v)

lemma slice_law (hd : ContDiffAt ℝ 2 d x) (hb : fderiv ℝ d x ≠ 0)
    (hs : ExponentialSlice contactMetric x p V)
    (hz : ∀ᶠ u in 𝓝 (0:Plane), d (p u) = 0) :
    TangentLaw d x ∧ ∀ v, fderiv ℝ d x v = 0 → ∃ u, fderiv ℝ p 0 u = v := by
  have h0 : p 0 = x := hs.2.2.2.1
  have ho : V ∈ 𝓝 (0:Plane) := hs.1.mem_nhds hs.2.1
  have ha (u : Plane) :
      fderiv ℝ d x (fderiv ℝ p 0 u) = 0 ∧
      fderiv ℝ (fderiv ℝ d) x (fderiv ℝ p 0 u) (fderiv ℝ p 0 u) =
        fderiv ℝ d x (connection x (fderiv ℝ p 0 u)) := by
    let P : ℝ → Space := fun t => p (t • u)
    let v : ℝ → Space := fun t => fderiv ℝ p (t • u) u
    have ht : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using (radial_deriv u 0).continuousAt.tendsto
    have hv : (0:ℝ) • u ∈ V := zero_smul ℝ u |>.symm ▸ hs.2.1
    have hP : P 0 = x := by simp [P,h0]
    have hpd : ∀ᶠ t in 𝓝 0, HasDerivAt P (v t) t := by
      filter_upwards [ht.eventually ho] with t h
      exact radial_velocity (hs.2.2.2.2.1.contDiffAt (hs.1.mem_nhds h))
    have hac : HasDerivAt v (second p ((0:ℝ) • u) u u) 0 :=
      radial_acceleration (hs.2.2.2.2.1.contDiffAt (hs.1.mem_nhds hv))
    have hh := level_acceleration (hP.symm ▸ hd) hpd hac (ht.eventually hz)
    rw [radial_eq hs u 0 hv] at hh
    simpa only [hP,v,zero_smul,h0,map_neg,← sub_eq_add_neg,sub_eq_zero] using hh
  have hr := kernel_range (hs.2.2.2.2.2.2.1 _ hs.2.1) hb (fun u => (ha u).1)
  refine ⟨?_,hr⟩
  intro v hv
  obtain ⟨u,rfl⟩ := hr _ hv
  exact (ha u).2

lemma tangent_near (hd : ContDiffAt ℝ ∞ d x) (hb : fderiv ℝ d x ≠ 0)
    (hr : ∀ᶠ y in 𝓝 x, y ∈ A → RuledAt contactMetric A y)
    (hz : ∀ᶠ y in 𝓝 x, y ∈ A → d y = 0) :
    ∀ᶠ y in 𝓝 x, y ∈ A → ContDiffAt ℝ 2 d y ∧ fderiv ℝ d y ≠ 0 ∧ TangentLaw d y := by
  have hc := (hd.fderiv_right (by simp : ∞ + 1 ≤ ∞)).continuousAt
  filter_upwards [hr,eventually_eventually_nhds.mpr hz,(hd.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).eventually
    (by simp),hc.eventually_ne hb] with y hy he hd' hb'
  intro ha
  obtain ⟨a,W,h,hw⟩ := hy ha
  have ht := (h.2.2.2.2.1.contDiffAt (h.1.mem_nhds h.2.1)).continuousAt.tendsto
  rw [h.2.2.2.1] at ht
  exact ⟨hd',hb',(slice_law hd' hb' h (hw.mp (ht.eventually he))).1⟩

end Obstruction

end Gromov.Controlled
end
