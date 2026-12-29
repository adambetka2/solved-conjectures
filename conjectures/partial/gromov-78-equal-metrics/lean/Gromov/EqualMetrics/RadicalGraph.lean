module

public import Gromov.EqualMetrics.RadicalRank
public import Gromov.EqualMetrics.PlaneObstruction
public import Gromov.EqualMetrics.RadicalTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Set Metric
variable {F G : R n → R q} {p : ℕ}

abbrev Param (n q : ℕ) := (R n × R q) × (R q →L[ℝ] R q)

def candidate (F G : R n → R q) (r : ℕ) (u : Param n q) :=
  Admissible (tangentMap F G u.1.1) (curvatureMap F G u.1.1) (G u.1.1) u.1.2 r u.2

def vector (G : R n → R q) (w : R q × ℝ) (u : Param n q) :=
  scaled (G u.1.1) (remainder u.2 u.1.2 w)

lemma vector_continuous (hg : Continuous G) (w : R q × ℝ) :
    Continuous (vector G w) := by
  change Continuous (fun u : Param n q =>
    (w.1 - u.2 (w.1 - w.2 • u.1.2),(w.2-0) • G u.1.1))
  fun_prop

lemma candidate_closed (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) (r : ℕ) :
    IsClosed {u | candidate F G r u} := by
  have he : {u | candidate F G r u} =
      {u : Param n q | ‖u.2‖ ≤ (q:ℝ)+1} ∩
      {u | size u.2.toLinearMap + n + r ≤ q+q} ∩
      (⋂ w, {u | pull (tangentMap F G u.1.1) (vector G w u) = 0}) ∩
      (⋂ w, {u | size (difference (curvatureMap F G u.1.1) (vector G w u)) ≤ r}) := by
    ext u
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter]
    exact ⟨fun h => ⟨⟨⟨h.bounded,h.cost⟩,h.valid⟩,h.small⟩,fun h =>
      ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩⟩
  rw [he]
  refine ((IsClosed.inter (isClosed_le continuous_snd.norm continuous_const) ?_).inter
    (isClosed_iInter ?_)).inter (isClosed_iInter ?_)
  · by_cases h : n+r ≤ q+q
    · convert (size_closed (E := R q) (F := R q) (q+q-(n+r))).preimage
        (continuous_snd : Continuous (Prod.snd : Param n q → R q →L[ℝ] R q)) using 1
      ext u
      simp only [mem_preimage,mem_ofPred_eq]
      omega
    · convert (isClosed_empty : IsClosed (∅ : Set (Param n q))) using 1
      ext u
      simp only [mem_ofPred_eq,notMem_empty,iff_false]
      omega
  · intro w
    have hu := vector_continuous (n := n) hg.continuous w
    have df := hf.continuous_fderiv (by simp)
    have dg := hg.continuous_fderiv (by simp)
    apply isClosed_eq _ continuous_const
    apply continuous_pi
    intro i
    change Continuous (fun u : Param n q =>
      (vector G w u).1 ⬝ᵥ fderiv ℝ F u.1.1 (basisVector i) -
      (vector G w u).2 ⬝ᵥ fderiv ℝ G u.1.1 (basisVector i))
    unfold dotProduct
    fun_prop
  · intro w
    have hu := vector_continuous (n := n) hg.continuous w
    have df := (hf.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
    have dg := (hg.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
    refine (size_closed r).preimage (f := fun u : Param n q =>
      (difference (curvatureMap F G u.1.1) (vector G w u)).toContinuousLinearMap) ?_
    apply continuous_clm_apply.mpr
    intro v
    apply continuous_pi
    intro i
    change Continuous (fun u : Param n q =>
      (vector G w u).1 ⬝ᵥ hess F u.1.1 v (basisVector i) -
      (vector G w u).2 ⬝ᵥ hess G u.1.1 v (basisVector i))
    unfold hess dotProduct
    fun_prop

def options (F G : R n → R q) := {z : R n × R q |
  z ∈ unitCube n ×ˢ closedBall (0 : R q) (1/8) ∧ ∃ r ≤ q+q, ∃ P, candidate F G r (z,P)}

lemma options_compact (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) :
    IsCompact (options F G) := by
  let K := (unitCube n ×ˢ closedBall (0 : R q) (1/8)) ×ˢ
    closedBall (0 : R q →L[ℝ] R q) ((q:ℝ)+1)
  have hc : IsCompact K := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod
    (isCompact_closedBall _ _)
  have he : options F G =
      ⋃ i : Fin (q+q+1), Prod.fst '' (K ∩ {u | candidate F G i.val u}) := by
    ext z
    constructor
    · rintro ⟨hz,r,hr,P,hP⟩
      exact mem_iUnion.mpr ⟨⟨r,by omega⟩,(z,P),⟨⟨hz,mem_closedBall_zero_iff.mpr hP.bounded⟩,hP⟩,rfl⟩
    · intro hz
      obtain ⟨i,⟨z,P⟩,⟨hk,hh⟩,rfl⟩ := mem_iUnion.mp hz
      exact ⟨hk.1,i.val,by omega,P,hh⟩
  rw [he]
  exact isCompact_iUnion (fun i => (hc.inter_right (candidate_closed hf hg _)).image continuous_fst)


lemma cube_data (n p : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F G : R n → R (n+p),
      (∀ x ∈ unitCube n, ‖dropTail n p (F x) - x‖ < ε ∧ ‖G x‖ < ε) →
      ∀ x ∈ unitCube n, ‖dropTail n p (F x) - x‖ < 1/8 ∧ G x ⬝ᵥ G x < (1/8:ℝ)^2 := by
  obtain ⟨ε,hε,he,hs⟩ := small_dot (n+p)
  exact ⟨ε,hε,fun _ G h x hx => ⟨(h x hx).1.trans_le he,hs (G x) (h x hx).2⟩⟩

theorem radical_exclusion : RadicalExclusion := by
  intro n p hn
  obtain ⟨ε,hε,hs⟩ := cube_data n p
  refine ⟨ε,hε,?_⟩
  intro F G hf hg hfi hgi hmetric h
  have P : Pair F G :=
    ⟨hf.of_le (by simp),hg.of_le (by simp),hfi,hgi,tangent_eq hmetric⟩
  have hd := hs F G h
  have hu : ∀ x ∈ unitCube n, ∃ t, (x,t) ∈ options F G := by
    intro x hx
    obtain ⟨t,ht,he⟩ := (P.flat x).admissible (G x)
    have ht' := dot_small (by norm_num : (0:ℝ) < 1/8) (ht.trans_lt (hd x hx).2)
    exact ⟨t,⟨hx,mem_closedBall_zero_iff.mpr ht'.le⟩,he⟩
  have hi : ball (0 : R n) (1/4) ⊆ center F '' shiftSet F G (p*(p+1)) := by
    intro y hy
    obtain ⟨x,hx,t,ht,hv,hc⟩ := graph_ball (center_smooth hf).continuous
      (options_compact hf hg) hu (fun z hz => hz.1.2)
      (fun x hx _ ht => center_distance F x ht (hd x hx).1) y hy
    have hh := radical_average (B := curvatureMap F G x) (b := G x) (p := p) rfl
      (P.flat x).inj (S := {s | (x,s) ∈ options F G}) (hu x hx) (fun s h => h.2) hv
    exact ⟨(x,t),⟨⟨hx,ht⟩,hh⟩,hc⟩
  have hb := P.shift_bound hf hg
    ⟨0,mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _ (by norm_num)) hi)⟩
  exact hn.not_ge (hb.trans_eq (by ring))

end Gromov.EqualMetrics.Normal
end
