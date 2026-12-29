module

public import Gromov.EqualMetrics.LevelChart

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Set Metric Module
variable {E F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ X]
open scoped NNReal ENNReal

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma smooth_d {U : Set E} {x : E} {f : E → F} (hf : ContDiffOn ℝ ∞ f U)
    (hu : IsOpen U) (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma lift_level {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {J : E →L[ℝ] F} {L : F →L[ℝ] ℝ} {M : A →L[ℝ] E} {P : F →L[ℝ] L.ker}
    (hu : ∃ u, L (J u) = 1) (hp : ∀ z, L z = 0 → (P z).val = z)
    (he : ∀ v, L (J (M v)) = 0) (hs : ∀ w, ∃ v, P (J (M v)) = w) :
    Function.Surjective J := by
  intro y
  obtain ⟨u,h⟩ := hu
  obtain ⟨v,hv⟩ := hs ⟨y - L y • J u,by
    change L (y - L y • J u) = 0
    rw [map_sub,map_smul,h,smul_eq_mul,mul_one,sub_self]⟩
  have hh : J (M v) = y - L y • J u := (hp _ (he v)).symm.trans (congrArg Subtype.val hv)
  exact ⟨M v + L y • u,by rw [map_add,map_smul,hh,sub_add_cancel]⟩

omit [FiniteDimensional ℝ X] in
lemma regular_fiber (m : ℕ) (hm : finrank ℝ E ≤ m)
    {U K : Set E} (hu : IsOpen U) (hk : K ⊆ U) (hc : IsCompact K)
    {f : E → F} {h : E → X} (hf : ContDiffOn ℝ ∞ f U) (hh : ContDiffOn ℝ ∞ h U)
    (hz : ∀ x ∈ K, h x = 0) (hi : (interior (f '' K)).Nonempty) :
    ∃ x ∈ K, ∀ v : F, ∃ u : E, fderiv ℝ f x u = v ∧ fderiv ℝ h x u = 0 := by
  induction m using Nat.strong_induction_on generalizing E F with
  | ind m ih =>
  obtain ⟨S,hsk,hsc,hsn,hs⟩ := thick_subset hc (hf.continuousOn.mono hk) hi
  have hsu := hsk.trans hk
  by_cases hst : Stationary S U
  · have hzero := hst.zero hu hsu hh (fun y hy => hz y (hsk hy))
    by_cases hdf : ∀ x ∈ S, fderiv ℝ f x = 0
    · obtain ⟨x,hx⟩ := hsn
      obtain ⟨T,ht,_,ht'⟩ := hs x hx univ univ_mem
      have hs' := ht.trans inter_subset_left
      let := finrank_zero_iff.mp
        (hst.thin hu hsu hf hdf (ht'.mono (interior_mono (image_mono hs'))))
      exact ⟨x,hsk hx,fun v => ⟨0,Subsingleton.elim _ _,map_zero _⟩⟩
    push Not at hdf
    obtain ⟨x,hx,hd⟩ := hdf
    obtain ⟨w,hw⟩ : ∃ w, fderiv ℝ f x w ≠ 0 := by
      by_contra! h
      exact hd (ContinuousLinearMap.ext h)
    obtain ⟨L,hL⟩ := SeparatingDual.exists_eq_one (R := ℝ) hw
    let g := L ∘ f
    have hg : ContDiffOn ℝ ∞ g U := L.contDiff.comp_contDiffOn hf
    have dg (y : E) (hy : y ∈ U) : fderiv ℝ g y = L.comp (fderiv ℝ f y) := by
      rw [show g = L ∘ f from rfl, fderiv_comp _ L.differentiableAt (smooth_d hf hu hy),L.fderiv]
    have hn : fderiv ℝ g x ≠ 0 := by
      intro he
      rw [dg x (hsu hx)] at he
      exact one_ne_zero (α := ℝ) (hL.symm.trans (congrArg (fun M : E →L[ℝ] ℝ => M w) he))
    obtain ⟨A,ha,p,D,hD,lev⟩ := level_chart hu (hsu hx) hg hn
    have hn' : ∀ᶠ y in 𝓝 x, fderiv ℝ g y ≠ 0 :=
      ((hg.contDiffAt (hu.mem_nhds (hsu hx))).fderiv_right (m := ∞) (by simp)).continuousAt.eventually
        (isOpen_ne.mem_nhds hn)
    obtain ⟨T,ht,htc,b,hb⟩ := hs x hx _ (inter_mem hD hn')
    have hts := ht.trans inter_subset_left
    let B := T ∩ g ⁻¹' {L b}
    have hbc : IsCompact B := htc.of_isClosed_subset
      ((hg.continuousOn.mono (hts.trans hsu)).preimage_isClosed_of_isClosed
        htc.isClosed isClosed_singleton) inter_subset_left
    obtain ⟨V,Q,hv,hq,hqd,hqg,hpq⟩ := lev (L b)
    have hbp (y : E) (hy : y ∈ B) := hpq y (ht hy.1).2.1 hy.2
    let P := L.projKerOfRightInverse ((ContinuousLinearMap.id ℝ ℝ).smulRight (fderiv ℝ f x w))
      (fun z => by change L (z • fderiv ℝ f x w) = z; rw [map_smul,hL,smul_eq_mul,mul_one])
    have proj (z : F) (e : L z = 0) : (P z).val = z := by
      change z - L z • fderiv ℝ f x w = z
      rw [e,zero_smul,sub_zero]
    let r := P ∘ (f ∘ Q)
    have hr : ContDiffOn ℝ ∞ r V := P.contDiff.comp_contDiffOn (hf.comp hqd hq)
    have hi' : (interior (r '' (p '' B))).Nonempty := by
      refine ⟨P b,mem_interior_iff_mem_nhds.mpr ?_⟩
      have hn : ContinuousAt (fun z : L.ker => b + (z - P b).val) (P b) := by fun_prop
      have hh' : b + (P b - P b).val ∈ interior (f '' T) := by simpa using hb
      filter_upwards [hn (isOpen_interior.mem_nhds hh')] with z hz'
      obtain ⟨y,hy,he⟩ := interior_subset hz'
      have hyb : y ∈ B := ⟨hy,show L (f y) = L b by
        rw [he,map_add,show L (z - P b).val = 0 from (z - P b).property,add_zero]⟩
      refine ⟨p y,⟨y,hyb,rfl⟩,?_⟩
      change P (f (Q (p y))) = z
      rw [(hbp y hyb).2,he,map_add,show P (z-P b).val = z-P b from
        Subtype.ext (proj _ (z-P b).property),add_sub_cancel]
    obtain ⟨z,hz',ho⟩ := ih (finrank ℝ A) (ha.trans_le hm) le_rfl hv
      (image_subset_iff.mpr (fun y hy => (hbp y hy).1)) (hbc.image p.continuous)
      hr (hh.comp hqd hq) (by
        rintro _ ⟨y,hy,rfl⟩
        rw [Function.comp_apply,(hbp y hy).2]
        exact hz y (hsk (hts hy.1))) hi'
    obtain ⟨y,hy,rfl⟩ := hz'
    have hQ := hbp y hy
    have hyu := hq hQ.1
    have hyn : fderiv ℝ g (Q (p y)) ≠ 0 := by rw [hQ.2]; exact (ht hy.1).2.2
    have dQ := smooth_d hqd hv hQ.1
    have onto : Function.Surjective (fderiv ℝ f (Q (p y))) := by
      refine lift_level (M := fderiv ℝ Q (p y)) ?_ proj ?_ ?_
      · obtain ⟨v,hv⟩ := unit_direction hyn
        rw [dg _ hyu] at hv
        exact ⟨v,hv⟩
      · intro v
        have eq : g ∘ Q =ᶠ[𝓝 (p y)] fun _ => L b := by
          filter_upwards [hv.mem_nhds hQ.1] with a ha using hqg a ha
        have de := eq.fderiv_eq (𝕜 := ℝ)
        rw [fderiv_comp _ (smooth_d hg hu hyu) dQ,dg _ hyu,fderiv_fun_const] at de
        exact congrArg (fun M : A →L[ℝ] ℝ => M v) de
      · intro v
        obtain ⟨u,he,_⟩ := ho v
        unfold r at he
        rw [fderiv_comp _ P.differentiableAt (smooth_d (hf.comp hqd hq) hv hQ.1),P.fderiv,
          fderiv_comp _ (smooth_d hf hu hyu) dQ] at he
        exact ⟨u,he⟩
    rw [hQ.2] at onto
    refine ⟨y,hsk (hts hy.1),fun v => ?_⟩
    obtain ⟨u,hu'⟩ := onto v
    exact ⟨u,hu',by rw [hzero y (hts hy.1)]; rfl⟩
  · unfold Stationary at hst
    push Not at hst
    obtain ⟨g,hg,hg0,x,hx,hd⟩ := hst
    obtain ⟨A,ha,p,D,hD,lev⟩ := level_chart hu (hsu hx) hg hd
    obtain ⟨T,ht,htc,hti⟩ := hs x hx D hD
    obtain ⟨V,Q,hv,hq,hqd,_,hpq⟩ := lev 0
    have he (y : E) (hy : y ∈ T) := hpq y (ht hy).2 (hg0 y (ht hy).1)
    have hi' : (interior ((f ∘ Q) '' (p '' T))).Nonempty := by
      apply hti.mono
      apply interior_mono
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨p y,⟨y,hy,rfl⟩,by simp [(he y hy).2]⟩
    obtain ⟨z,hz',ho⟩ := ih (finrank ℝ A) (ha.trans_le hm) le_rfl hv
      (image_subset_iff.mpr (fun y hy => (he y hy).1)) (htc.image p.continuous)
      (hf.comp hqd hq) (hh.comp hqd hq) (by
        rintro _ ⟨y,hy,rfl⟩
        rw [Function.comp_apply,(he y hy).2]
        exact hz y (hsk (ht hy).1)) hi'
    obtain ⟨y,hy,rfl⟩ := hz'
    have hQ := he y hy
    have dQ := smooth_d hqd hv hQ.1
    refine ⟨y,hsk (ht hy).1,fun v => ?_⟩
    obtain ⟨u,hu',hv'⟩ := ho v
    rw [fderiv_comp _ (smooth_d hf hu (hq hQ.1)) dQ,hQ.2] at hu'
    rw [fderiv_comp _ (smooth_d hh hu (hq hQ.1)) dQ,hQ.2] at hv'
    exact ⟨fderiv ℝ Q (p y) u,hu',hv'⟩

end Gromov.EqualMetrics.Normal
end
