module

public import Gromov.EqualMetrics.ThinCover
public import Gromov.EqualMetrics.PlaneObstruction

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Set Metric Module
abbrev Motion (q : ℕ) := (R q →ₗ[ℝ] R q) × R q
abbrev Lifted (q : ℕ) := Twin q × ℝ
abbrev Plane (q : ℕ) := Submodule ℝ (Lifted q)

def graphMap (A : Motion q) : (R q × ℝ) →ₗ[ℝ] Lifted q :=
  let p := LinearMap.fst ℝ (R q) ℝ
  let t := LinearMap.snd ℝ (R q) ℝ
  (p.prod (A.1.comp p + t.smulRight A.2)).prod t

def motionPlane (A : Motion q) : Plane q := LinearMap.range (graphMap A)

def contactMap (F G : R n → R q) (x : R n) : (R n × ℝ) →ₗ[ℝ] Lifted q :=
  let p := LinearMap.fst ℝ (R n) ℝ
  let t := LinearMap.snd ℝ (R n) ℝ
  ((tangentMap F G x).comp p + t.smulRight (F x,G x)).prod t

lemma contact_apply (F G : R n → R q) (x : R n) (w : R n × ℝ) :
    contactMap F G x w =
      ((fderiv ℝ F x w.1 + w.2 • F x,fderiv ℝ G x w.1 + w.2 • G x),w.2) := rfl

variable {F G : R n → R q}

def contact (F G : R n → R q) (x : R n) : Plane q := LinearMap.range (contactMap F G x)

lemma contact_rank (hi : ∀ x, Function.Injective (fderiv ℝ F x)) (x : R n) :
    finrank ℝ (contact F G x) = n+1 := by
  have he : Function.Injective (contactMap F G x) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v,t⟩ h
    have ht : t = 0 := congrArg Prod.snd h
    have hv : fderiv ℝ F x v + t • F x = 0 :=
      congrArg (fun z : Lifted q => z.1.1) h
    rw [ht,zero_smul,add_zero] at hv
    exact Prod.ext (hi x (hv.trans (map_zero _).symm)) ht
  rw [contact,LinearMap.finrank_range_of_inj he,finrank_prod,finrank_fin_fun,finrank_self]

lemma graph_match (x : R n) (A : Motion q) (h : contact F G x ≤ motionPlane A) :
    G x = A.1 (F x) + A.2 := by
  have he : ((F x,G x),(1:ℝ)) ∈ contact F G x :=
    ⟨(0,1),by simp [contact_apply]⟩
  obtain ⟨⟨y,t⟩,hy⟩ := h he
  change ((y,A.1 y + t • A.2),t) = ((F x,G x),1) at hy
  simp only [Prod.mk.injEq] at hy
  rw [← hy.1.1,← hy.1.2,hy.2,one_smul]

lemma contact_closed (hf : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 G) (P : Plane q) :
    IsClosed {x | contact F G x ≤ P} := by
  have he : {x | contact F G x ≤ P} = ⋂ w, {x | contactMap F G x w ∈ P} := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter]
    exact ⟨fun h w => h ⟨w,rfl⟩,by rintro h _ ⟨w,rfl⟩; exact h w⟩
  rw [he]
  apply isClosed_iInter
  intro w
  have df := hf.continuous_fderiv one_ne_zero
  have dg := hg.continuous_fderiv one_ne_zero
  have cf := hf.continuous
  have cg := hg.continuous
  have h : Continuous (fun x => contactMap F G x w) := by
    simp only [contact_apply]
    fun_prop
  exact P.isClosed_of_finiteDimensional.preimage h

lemma finite_interior {ι : Type} (I : Finset ι) (V W : ι → Set (R n))
    (hv : ∀ i, IsClosed (V i)) (hw : ∀ i, IsClosed (W i))
    (hc : ∀ i, interior (V i) ⊆ W i)
    (hu : ∀ x ∈ unitCube n, ∃ i ∈ I, x ∈ V i) :
    ∀ x ∈ unitCube n, ∃ i ∈ I, x ∈ W i := by
  let A := ⋃ i ∈ I, W i
  have ha : IsClosed A := isClosed_biUnion_finset (fun i _ => hw i)
  have he : IsNowhereDense (⋃ i ∈ I, frontier (V i)) :=
    IsNowhereDense.biUnion fun i _ => isClosed_frontier.isNowhereDense_iff.mpr (interior_frontier (hv i))
  have hs : ball (0 : R n) 1 ⊆ A := by
    intro x hx
    by_contra hn
    have hm : (⋃ i ∈ I, frontier (V i)) ∈ 𝓝 x := by
      filter_upwards [isOpen_ball.mem_nhds hx,ha.isOpen_compl.mem_nhds hn] with y hy hy'
      obtain ⟨i,hi,hv'⟩ := hu y (ball_subset_closedBall hy)
      refine mem_iUnion₂.mpr ⟨i,hi,?_⟩
      rw [(hv i).frontier_eq]
      exact ⟨hv',fun hh => hy' (mem_iUnion₂.mpr ⟨i,hi,hc i hh⟩)⟩
    exact isNowhereDense_iff_forall_notMem_nhds.mp he x (mem_of_mem_nhds hm)
      (mem_of_superset hm subset_closure)
  have hsub := closure_minimal hs ha
  rw [closure_ball _ one_ne_zero] at hsub
  intro x hx
  obtain ⟨i,hi,hw'⟩ := mem_iUnion₂.mp (hsub hx)
  exact ⟨i,hi,hw'⟩

lemma contact_cover (hf : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 G) (S : Finset (Motion q))
    (h : ∀ x ∈ unitCube n, ∃ A ∈ S, G x = A.1 (F x) + A.2) :
    ∀ x ∈ unitCube n, ∃ A ∈ S, contact F G x ≤ motionPlane A := by
  apply finite_interior S (fun A => {x | G x = A.1 (F x) + A.2})
    (fun A => {x | contact F G x ≤ motionPlane A})
    (fun A => isClosed_eq hg.continuous ((A.1.continuous_of_finiteDimensional.comp hf.continuous).add
      continuous_const)) (fun _ => contact_closed hf hg _) _ h
  intro A x hx
  let L := A.1.toContinuousLinearMap
  have he : G =ᶠ[𝓝 x] fun y => L (F y) + A.2 := mem_interior_iff_mem_nhds.mp hx
  have hd := ((L.hasFDerivAt.comp x ((hf.differentiable one_ne_zero) x).hasFDerivAt).add_const
    A.2).congr_of_eventuallyEq he
  rintro _ ⟨⟨v,t⟩,rfl⟩
  refine ⟨(fderiv ℝ F x v + t • F x,t),Prod.ext (Prod.ext rfl ?_) rfl⟩
  change A.1 (fderiv ℝ F x v + t • F x) + t • A.2 = fderiv ℝ G x v + t • G x
  rw [hd.fderiv,he.eq_of_nhds,map_add,map_smul,smul_add,add_assoc]
  rfl

end Gromov.EqualMetrics.Normal
end
