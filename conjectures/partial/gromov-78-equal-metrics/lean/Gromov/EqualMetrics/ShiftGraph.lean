module

public import Gromov.EqualMetrics.PlaneTarget
public import Mathlib.Analysis.Convex.PartitionOfUnity

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Set Metric

abbrev unitCube (n : ℕ) := closedBall (0 : R n) 1

def nearby (A : Set (R n × R q)) (x : R n) (δ : ℝ) :=
  {t | ∃ z, (z,t) ∈ A ∧ dist z x < δ}

variable {A : Set (R n × R q)}

lemma local_average (hn : ∀ x ∈ unitCube n, ∃ t, (x,t) ∈ A)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ a : C(R n,R q), ∀ x ∈ unitCube n, a x ∈ convexHull ℝ (nearby A x δ) := by
  let T (x : R n) := {t | x ∈ unitCube n → t ∈ convexHull ℝ (nearby A x δ)}
  have hc (x : R n) : Convex ℝ (T x) :=
    fun _ hu _ hv _ _ ha hb he hx => convex_convexHull ℝ _ (hu hx) (hv hx) ha hb he
  apply exists_continuous_forall_mem_convex_of_local_const hc
  intro x
  by_cases hx : x ∈ unitCube n
  · obtain ⟨t,ht⟩ := hn x hx
    refine ⟨t,?_⟩
    filter_upwards [ball_mem_nhds x hd] with y hy
    exact fun _ => subset_convexHull ℝ _ ⟨x,ht,(dist_comm x y).trans_lt (mem_ball.mp hy)⟩
  · refine ⟨0,?_⟩
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    exact fun h => (hy h).elim

lemma average_limit (ha : IsCompact A) {x : R n} {t : R q}
    {z : ℕ → R n × R q} {δ : ℕ → ℝ}
    (hz : Tendsto z atTop (𝓝 (x,t))) (hd : Tendsto δ atTop (𝓝 0))
    (hm : ∀ i, (z i).2 ∈ convexHull ℝ (nearby A (z i).1 (δ i))) :
    t ∈ closure (convexHull ℝ {s | (x,s) ∈ A}) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let S := convexHull ℝ {s | (x,s) ∈ A}
  let V := thickening (ε/2) S
  have he : 0 < ε/2 := by positivity
  have ht := (ha.diff (isOpen_thickening.preimage (continuous_snd :
    Continuous (Prod.snd : R n × R q → R q)) : IsOpen (Prod.snd ⁻¹' V))).image continuous_fst
  have hx : x ∉ Prod.fst '' (A \ Prod.snd ⁻¹' V) := by
    rintro ⟨⟨y,s⟩,⟨hy,hs⟩,rfl⟩
    exact hs (mem_thickening_iff.mpr ⟨s,subset_convexHull ℝ _ hy,by simpa using he⟩)
  obtain ⟨r,hr,hru⟩ := Metric.mem_nhds_iff.mp (ht.isClosed.isOpen_compl.mem_nhds hx)
  have hr' : 0 < r/2 := by positivity
  obtain ⟨i,⟨hi,hj⟩,hk⟩ := (((Metric.tendsto_nhds.mp (continuous_fst.continuousAt.tendsto.comp hz) (r/2) hr').and
    (hd.eventually (gt_mem_nhds hr'))).and (Metric.tendsto_nhds.mp (continuous_snd.continuousAt.tendsto.comp hz) (ε/2) he)).exists
  have hs : nearby A (z i).1 (δ i) ⊆ V := by
    rintro s ⟨y,hy,hd'⟩
    by_contra hn
    have hu : y ∈ ball x r := mem_ball.mpr (lt_of_le_of_lt (dist_triangle y (z i).1 x)
      (by change dist (z i).1 x < r/2 at hi; linarith))
    exact hru hu ⟨(y,s),⟨hy,hn⟩,rfl⟩
  obtain ⟨b,hb,hb'⟩ := mem_thickening_iff.mp
    (convexHull_min hs ((convex_convexHull ℝ _).thickening _) (hm i))
  refine ⟨b,hb,lt_of_le_of_lt (dist_triangle t (z i).2 b) ?_⟩
  change dist (z i).2 t < ε/2 at hk
  rw [dist_comm t]
  linarith

lemma graph_ball {H : R n × R q → R n} (hc : Continuous H)
    (ha : IsCompact A) (hn : ∀ x ∈ unitCube n, ∃ t, (x,t) ∈ A)
    (hb : ∀ z ∈ A, z.2 ∈ closedBall (0 : R q) (1/8))
    (he : ∀ x ∈ unitCube n, ∀ t ∈ closedBall (0 : R q) (1/8), ‖H (x,t) - x‖ < 1/4) :
    ∀ y ∈ ball (0 : R n) (1/4), ∃ x ∈ unitCube n, ∃ t ∈ closedBall (0 : R q) (1/8),
      t ∈ closure (convexHull ℝ {s | (x,s) ∈ A}) ∧ H (x,t) = y := by
  intro y hy
  let δ (i : ℕ) := (1 : ℝ)/(i+1)
  have hall (i : ℕ) :
      ∃ z ∈ unitCube n ×ˢ closedBall (0 : R q) (1/8),
        z.2 ∈ convexHull ℝ (nearby A z.1 (δ i)) ∧ H z = y := by
    obtain ⟨a,hs⟩ := local_average hn (show 0 < δ i by unfold δ; positivity)
    have hsmall (x : R n) (hx : x ∈ unitCube n) : a x ∈ closedBall (0 : R q) (1/8) := by
      apply convexHull_min _ (convex_closedBall _ _) (hs x hx)
      rintro s ⟨z,hz,_⟩
      exact hb (z,s) hz
    obtain ⟨x,hx,hxy⟩ := Folding.ball_witness (hc.comp (continuous_id.prodMk a.continuous))
      (fun x hx => he x (mem_closedBall_zero_iff.mpr hx) _ (hsmall x (mem_closedBall_zero_iff.mpr hx))) hy
    exact ⟨(x,a x),⟨hx,hsmall x hx⟩,hs x hx,hxy⟩
  choose z hz hm hzy using hall
  obtain ⟨⟨x,t⟩,hxt,φ,hφ,ht⟩ :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).tendsto_subseq hz
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨x,hxt.1,t,hxt.2,average_limit ha ht (hd.comp hφ.tendsto_atTop) (fun i => hm (φ i)),
    tendsto_nhds_unique ((hc.tendsto _).comp ht)
      (tendsto_const_nhds.congr (fun i => (hzy (φ i)).symm))⟩

end Gromov.EqualMetrics.Normal
end
