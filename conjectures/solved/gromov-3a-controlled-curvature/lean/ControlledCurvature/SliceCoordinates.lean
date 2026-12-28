module

public import ControlledCurvature.SignBoundary
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

namespace Obstruction

open Module

private lemma extend_derivative (L : Plane →L[ℝ] Space) (hL : Function.Injective L) :
    ∃ (v : Space) (T : Box ≃L[ℝ] Space), ∀ z, T z = L z.1 + z.2 • v := by
  have hd : finrank ℝ (LinearMap.range L.toLinearMap) < finrank ℝ Space := by
    rw [LinearMap.finrank_range_of_inj (f := L.toLinearMap) hL]
    simp [Space,Plane,R]
  obtain ⟨v,hv⟩ := Submodule.exists_of_finrank_lt _ hd
  let A : Box →L[ℝ] Space := L.comp (ContinuousLinearMap.fst ℝ Plane ℝ) +
    (ContinuousLinearMap.snd ℝ Plane ℝ).smulRight v
  have hi : Function.Injective A.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,t⟩ h
    change L u + t • v = 0 at h
    have ht : t = 0 := by
      by_contra ht
      exact hv t ht ⟨-u,by change L (-u) = _; rw [map_neg]; exact neg_eq_of_add_eq_zero_right h⟩
    subst t
    rw [zero_smul,add_zero] at h
    exact Prod.ext (hL (h.trans (map_zero L).symm)) rfl
  have he : finrank ℝ Box = finrank ℝ Space := by simp [Box,Space,Plane,R,finrank_prod]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he
    (f := A.toLinearMap)).mp hi
  exact ⟨v,ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs),fun _ => rfl⟩

private lemma embedded_near {p : Plane → Space} {V : Set Plane}
    (h0 : 0 ∈ V) (hp : IsEmbedding (V.domRestrict p))
    {s : Set Plane} (hs : s ∈ 𝓝 (0:Plane)) :
    ∀ᶠ y in 𝓝 (p 0), ∀ u ∈ V, p u = y → u ∈ s := by
  let a : V := ⟨0,h0⟩
  have he : ((↑) : V → Plane) ⁻¹' s ∈ 𝓝 a := continuous_subtypeVal.continuousAt hs
  rw [hp.isInducing.nhds_eq_comap,mem_comap] at he
  obtain ⟨t,ht,he⟩ := he
  filter_upwards [show t ∈ 𝓝 (p 0) from ht] with y hy
  intro u hu h
  exact he (show (⟨u,hu⟩ : V) ∈ (V.domRestrict p) ⁻¹' t from
    show p u ∈ t from h.symm ▸ hy)

structure SliceChart (p : Plane → Space) (V : Set Plane) where
  e : OpenPartialHomeomorph Box Space
  center : 0 ∈ e.source
  sheet : ∀ u, e (u,0) = p u
  off : ∀ᶠ z in 𝓝 (0:Box), z.2 ≠ 0 → e z ∉ p '' V
  change : ContDiffAt ℝ ∞ e 0
  back : ContDiffAt ℝ ∞ e.symm (e 0)

variable {g : Space → Mat 5} {x : Space} {p : Plane → Space} {V : Set Plane}

theorem slice_coordinates (h : ExponentialSlice g x p V) : Nonempty (SliceChart p V) := by
  obtain ⟨ho,h0,_,_,hp,hi,hL,_⟩ := h
  have hpc := hp.contDiffAt (ho.mem_nhds h0)
  obtain ⟨v,T,hT⟩ := extend_derivative _ (hL 0 h0)
  let F : Box → Space := fun z => p z.1 + z.2 • v
  have hf : ContDiffAt ℝ ∞ F 0 := (hpc.comp (0:Box) contDiffAt_fst).add
    (contDiffAt_snd.smul contDiffAt_const)
  have hd : HasFDerivAt F T.toContinuousLinearMap 0 := by
    have hm := (((hpc.differentiableAt (by simp)).hasFDerivAt.comp (0:Box) hasFDerivAt_fst).add
      (hasFDerivAt_snd.smul_const v))
    convert hm using 1
    · rfl
    apply ContinuousLinearMap.ext
    intro z
    exact hT z
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hf.toOpenPartialHomeomorph F hd hn
  have he : 0 ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hd hn
  have hh (u) : e (u,0) = p u := by change p u + (0:ℝ) • v = _; simp
  refine ⟨⟨e,he,hh,?_,hf,hf.to_localInverse hd hn⟩⟩
  have hs : {u : Plane | ((u,0):Box) ∈ e.source} ∈ 𝓝 (0:Plane) :=
    ((continuous_id.prodMk continuous_const).continuousAt (e.open_source.mem_nhds he))
  have hnear := embedded_near h0 hi hs
  rw [← hh] at hnear
  filter_upwards [e.open_source.mem_nhds he,(e.continuousAt he).tendsto.eventually hnear]
    with z hz ht
  rintro hne ⟨u,hu,hu'⟩
  exact hne (congrArg Prod.snd (e.injOn hz (ht u hu hu') ((hh u).trans hu').symm))

lemma SliceChart.defining (c : SliceChart p V) :
    ∃ d : Space → ℝ, ContDiffAt ℝ ∞ d (p 0) ∧ fderiv ℝ d (p 0) ≠ 0 ∧
      ∀ᶠ y in 𝓝 (p 0), y ∈ p '' V → d y = 0 := by
  let d : Space → ℝ := fun y => (c.e.symm y).2
  have he : c.e 0 = p 0 := c.sheet 0
  have hd : ContDiffAt ℝ ∞ d (c.e 0) := contDiffAt_snd.comp _ c.back
  refine ⟨d,he ▸ hd,?_,?_⟩
  · rw [← he]
    intro hz
    have heq : d ∘ c.e =ᶠ[𝓝 (0:Box)] Prod.snd := by
      filter_upwards [c.e.open_source.mem_nhds c.center] with z h
      exact congrArg Prod.snd (c.e.left_inv h)
    have h := (hd.differentiableAt (by simp)).hasFDerivAt.comp 0
      (c.change.differentiableAt (by simp)).hasFDerivAt
    have hh := h.unique (hasFDerivAt_snd.congr_of_eventuallyEq heq)
    rw [hz] at hh
    have hc := DFunLike.congr_fun hh ((0:Plane),(1:ℝ))
    exact zero_ne_one (α := ℝ) hc
  rw [← he]
  have ht := c.e.map_source c.center
  have hf := c.off
  rw [← c.e.left_inv c.center] at hf
  filter_upwards [c.e.open_target.mem_nhds ht,(c.e.symm.continuousAt ht).tendsto.eventually hf]
    with y hy ho
  intro h
  exact by_contra fun hn => ho hn (by rw [c.e.right_inv hy]; exact h)

end Obstruction

end Gromov.Controlled
end
