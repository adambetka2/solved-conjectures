module

public import Gromov.EqualMetrics.PlaneTarget
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.MetricSpace.HausdorffDimension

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

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma thick_subset {f : E → F} {K : Set E} (hc : IsCompact K)
    (hf : ContinuousOn f K) (hi : (interior (f '' K)).Nonempty) :
    ∃ S ⊆ K, IsCompact S ∧ S.Nonempty ∧
      ∀ x ∈ S, ∀ U ∈ 𝓝 x, ∃ T ⊆ S ∩ U, IsCompact T ∧ (interior (f '' T)).Nonempty := by
  let O := interior (f '' K)
  let A : Set (Set E) := {s | s ⊆ K ∧ IsClosed s ∧ O ⊆ f '' s}
  have hz : ∀ c ⊆ A, IsChain (· ⊆ ·) c → c.Nonempty → ∃ t ∈ A, ∀ s ∈ c, t ⊆ s := by
    intro c hca hch hne
    let : Nonempty c := hne.to_subtype
    let t := ⋂ s : c, s.val
    have ht (s : c) : t ⊆ s.val := iInter_subset _ s
    obtain ⟨s⟩ := ‹Nonempty c›
    refine ⟨t,⟨(ht s).trans (hca s.property).1,isClosed_iInter (fun a => (hca a.property).2.1),?_⟩,
      fun a ha => ht ⟨a,ha⟩⟩
    intro y hy
    let D (a : c) := a.val ∩ f ⁻¹' {y}
    have hd : Directed (· ⊇ ·) D := by
      intro a b
      obtain ⟨u,hu,hv⟩ := (show IsChain (fun a b : Set E => b ⊆ a) c from hch.symm).directedOn.directed_val a b
      exact ⟨u,inter_subset_inter_left _ hu,inter_subset_inter_left _ hv⟩
    have hn (a : c) : (D a).Nonempty := by
      obtain ⟨x,hx,he⟩ := (hca a.property).2.2 hy
      exact ⟨x,hx,he⟩
    have hcl (a : c) : IsClosed (D a) :=
      (hf.mono (hca a.property).1).preimage_isClosed_of_isClosed (hca a.property).2.1 isClosed_singleton
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      D hd hn (fun a => hc.of_isClosed_subset (hcl a) (inter_subset_left.trans (hca a.property).1)) hcl
    exact ⟨x,mem_iInter.mpr fun a => (mem_iInter.mp hx a).1,(mem_iInter.mp hx s).2⟩
  obtain ⟨S,hs,hm⟩ := zorn_superset_nonempty A hz K ⟨Subset.rfl,hc.isClosed,interior_subset⟩
  have hsc := hc.of_isClosed_subset hm.1.2.1 hs
  refine ⟨S,hs,hsc,(hi.mono hm.1.2.2).of_image,?_⟩
  intro x hx U hu
  obtain ⟨r,hr,hru⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  let V := ball x r
  have hd := hsc.diff (isOpen_ball (x := x) (ε := r))
  have he : ¬ O ⊆ f '' (S \ V) := by
    intro h
    exact (hm.le_of_le ⟨sdiff_subset.trans hs,hd.isClosed,h⟩ sdiff_subset hx).2 (mem_ball_self hr)
  obtain ⟨y,hy,hy'⟩ := not_subset.mp he
  refine ⟨S ∩ closedBall x r,inter_subset_inter_right _ hru,hsc.inter_right isClosed_closedBall,y,?_⟩
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [isOpen_interior.mem_nhds hy,
    (hd.image_of_continuousOn (hf.mono (sdiff_subset.trans hs))).isClosed.isOpen_compl.mem_nhds hy']
    with z hz hz'
  obtain ⟨w,hw,rfl⟩ := hm.1.2.2 hz
  exact ⟨w,⟨hw,ball_subset_closedBall (by by_contra hn; exact hz' ⟨w,⟨hw,hn⟩,rfl⟩)⟩,rfl⟩

end Gromov.EqualMetrics.Normal
end
