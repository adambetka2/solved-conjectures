module

public import ControlledCurvature.Statement

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

namespace Obstruction

open Metric

abbrev Space := R 5
abbrev Plane := R 4
abbrev Box := Plane × ℝ

def boundary (D : Space → ℝ) : Set Space := frontier (closure {x | 0 < D x})

lemma boundary_zero {D : Space → ℝ} (hc : Continuous D) {x : Space}
    (hx : x ∈ boundary D) : D x = 0 := by
  have hp : x ∈ closure {y | 0 < D y} := by
    simpa only [closure_closure] using frontier_subset_closure hx
  have hn : x ∈ {y | 0 ≤ D y} :=
    closure_minimal (fun y hy => le_of_lt hy) (isClosed_le continuous_const hc) hp
  refine le_antisymm (not_lt.mp fun ht => hx.2 ?_) hn
  exact interior_maximal subset_closure (isOpen_lt continuous_const hc) ht

lemma boundary_nonempty {D : Space → ℝ} (hc : Continuous D) {x y : Space}
    (hx : 0 < D x) (hy : D y < 0) : (boundary D).Nonempty := by
  by_contra he
  have hcl : IsClopen (closure {u | 0 < D u}) :=
    isClopen_iff_frontier_eq_empty.mpr (not_nonempty_iff_eq_empty.mp he)
  have hy' : y ∈ closure {u | 0 < D u} := by
    rw [hcl.eq_univ ⟨x,subset_closure hx⟩]
    exact mem_univ _
  exact hy.not_ge (show y ∈ {u | 0 ≤ D u} from
    closure_minimal (fun u hu => le_of_lt hu) (isClosed_le continuous_const hc) hy')

private lemma side_choice {A S : Set Space} (h : IsPreconnected S)
    (hd : ∀ x ∈ S, x ∉ frontier (closure A)) :
    S ⊆ closure A ∨ S ⊆ (closure A)ᶜ := by
  have he : S ⊆ interior (closure A) ∪ (closure A)ᶜ := by
    intro x hx
    by_cases hm : x ∈ closure A
    · exact Or.inl (by_contra fun hn => hd x hx ⟨subset_closure hm,hn⟩)
    exact Or.inr hm
  exact (h.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) he).imp_left fun hu => hu.trans interior_subset

private lemma sides_closure {e : OpenPartialHomeomorph Box Space}
    {r : ℝ} (hr : 0 < r)
    (hs : ball (0:Plane) r ×ˢ Ioo (-r) r ⊆ e.source) {u : Plane} (hu : u ∈ ball (0:Plane) r) :
    e (u,0) ∈ closure (e '' (ball (0:Plane) r ×ˢ Ioo 0 r)) ∧
    e (u,0) ∈ closure (e '' (ball (0:Plane) r ×ˢ Ioo (-r) 0)) := by
  have hc := e.continuousAt (hs (show (u,0) ∈ _ from ⟨hu,neg_lt_zero.mpr hr,hr⟩))
  constructor
  · apply hc.continuousWithinAt.mem_closure_image
    rw [closure_prod_eq,closure_Ioo hr.ne]
    exact ⟨subset_closure hu,le_rfl,hr.le⟩
  apply hc.continuousWithinAt.mem_closure_image
  rw [closure_prod_eq,closure_Ioo (neg_lt_zero.mpr hr).ne]
  exact ⟨subset_closure hu,(neg_lt_zero.mpr hr).le,le_rfl⟩

private lemma sides_cover {e : OpenPartialHomeomorph Box Space}
    {r : ℝ} (hr : 0 < r) (hs : ball (0:Plane) r ×ˢ Ioo (-r) r ⊆ e.source)
    {A : Set Space} (hA : IsClosed A) (ha : e '' (ball (0:Plane) r ×ˢ Ioo 0 r) ⊆ A)
    (hb : e '' (ball (0:Plane) r ×ˢ Ioo (-r) 0) ⊆ A) : A ∈ 𝓝 (e 0) := by
  have hz : (0:Box) ∈ ball (0:Plane) r ×ˢ Ioo (-r) r :=
    ⟨mem_ball_self hr,neg_lt_zero.mpr hr,hr⟩
  refine mem_of_superset (e.image_mem_nhds (hs hz) ((isOpen_ball.prod isOpen_Ioo).mem_nhds hz)) ?_
  rintro _ ⟨⟨u,t⟩,⟨hu,hl,hr'⟩,rfl⟩
  rcases lt_trichotomy t 0 with ht|ht|ht
  · exact hb ⟨(u,t),⟨hu,hl,ht⟩,rfl⟩
  · subst t
    exact closure_minimal ha hA (sides_closure hr hs hu).1
  exact ha ⟨(u,t),⟨hu,ht,hr'⟩,rfl⟩

theorem boundary_patch {D : Space → ℝ} (hc : Continuous D)
    {e : OpenPartialHomeomorph Box Space} (he : 0 ∈ e.source)
    (hx : e 0 ∈ boundary D)
    (ho : ∀ᶠ z in 𝓝 (0:Box), z.2 ≠ 0 → e z ∉ boundary D) :
    ∀ᶠ u in 𝓝 (0:Plane), e (u,0) ∈ boundary D := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_source.mem_nhds he) ho)
  have hs : ball (0:Plane) r ×ˢ Ioo (-r) r ⊆ e.source ∩ {z | z.2 ≠ 0 → e z ∉ boundary D} := by
    rintro ⟨u,t⟩ ⟨hu,ht⟩
    apply hb
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hu,by simpa [Real.dist_eq,abs_lt] using ht⟩
  have h1 : ball (0:Plane) r ×ˢ Ioo 0 r ⊆ ball (0:Plane) r ×ˢ Ioo (-r) r :=
    fun z hz => ⟨hz.1,(neg_lt_zero.mpr hr).trans hz.2.1,hz.2.2⟩
  have h2 : ball (0:Plane) r ×ˢ Ioo (-r) 0 ⊆ ball (0:Plane) r ×ˢ Ioo (-r) r :=
    fun z hz => ⟨hz.1,hz.2.1,hz.2.2.trans hr⟩
  have hse := hs.trans inter_subset_left
  have side {I : Set ℝ} (hi : IsPreconnected I) (hn : ∀ t ∈ I, t ≠ 0)
      (hsub : ball (0:Plane) r ×ˢ I ⊆ ball (0:Plane) r ×ˢ Ioo (-r) r) :=
    side_choice (A := {x | 0 < D x})
      (((convex_ball (0:Plane) r).isPreconnected.prod hi).image e
        (e.continuousOn.mono (hsub.trans hse)))
      (by rintro _ ⟨z,hz,rfl⟩; exact (hs (hsub hz)).2 (hn _ hz.2))
  filter_upwards [ball_mem_nhds (0:Plane) hr] with u hu
  obtain ⟨hpos,hneg⟩ := sides_closure hr hse hu
  rw [boundary,frontier_eq_closure_inter_closure]
  rcases side isPreconnected_Ioo (fun _ ht => ht.1.ne') h1 with ha|ha <;>
    rcases side isPreconnected_Ioo (fun _ ht => ht.2.ne) h2 with hb|hb
  · exact (hx.2 (mem_interior_iff_mem_nhds.mpr (sides_cover hr hse isClosed_closure ha hb))).elim
  · exact ⟨closure_mono ha hpos,closure_mono hb hneg⟩
  · exact ⟨closure_mono hb hneg,closure_mono ha hpos⟩
  let A := {x | 0 < D x}
  have hopen : IsOpen A := isOpen_lt continuous_const hc
  have haa : (closure A)ᶜ ⊆ Aᶜ := compl_subset_compl.mpr subset_closure
  have hn : Aᶜ ∈ 𝓝 (e 0) := sides_cover hr hse hopen.isClosed_compl (ha.trans haa) (hb.trans haa)
  have hin : e 0 ∈ closure A := by simpa only [closure_closure] using frontier_subset_closure hx
  exact (mem_closure_iff_nhds.mp hin _ hn |>.ne_empty (compl_inter_self _)).elim

end Obstruction

end Gromov.Controlled
end
