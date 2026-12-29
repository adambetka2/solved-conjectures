module

public import Gromov.EqualMetrics.MotionGraphs

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Set Metric Module

lemma contact_colors {F G : R n → R q} (hn : q < 2*n)
    (hf : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 G) (hi : ∀ x, Function.Injective (fderiv ℝ F x))
    (S : Finset (Motion q)) (hc : ∀ x ∈ unitCube n, ∃ A ∈ S, contact F G x ≤ motionPlane A)
    (hb : ∀ A ∈ S, ∀ x ∈ unitCube n, ∀ y ∈ unitCube n,
      contact F G x ≤ motionPlane A → contact F G y ≤ motionPlane A → ‖x - y‖ < 1/8) : False := by
  classical
  let T := motionPlane '' (S : Set (Motion q))
  let D (x : R n) := {P ∈ T | contact F G x ≤ P}
  let m (x : R n) := sInf (D x)
  have he (x : R n) : contact F G x ≤ m x := le_sInf (fun _ h => h.2)
  have ht (x : R n) (hx : x ∈ unitCube n) : ∃ A ∈ S, m x ≤ motionPlane A := by
    obtain ⟨A,hA,h⟩ := hc x hx
    exact ⟨A,hA,sInf_le (show motionPlane A ∈ D x from ⟨⟨A,hA,rfl⟩,h⟩)⟩
  let I := m '' unitCube n
  have hI : I.Finite := by
    apply (((S.finite_toSet.image motionPlane).powerset).image sInf).subset
    rintro _ ⟨x,_,rfl⟩
    exact ⟨D x,fun _ h => h.1,rfl⟩
  let := hI.fintype
  let C (P : I) := unitCube n ∩ {x | contact F G x ≤ P.val}
  let d (P : I) := finrank ℝ P.val
  have sup (P : I) : ∃ A ∈ S, P.val ≤ motionPlane A := by
    obtain ⟨x,hx,hP⟩ := P.property
    rw [← hP]
    exact ht x hx
  apply color_cover hn C d
  · intro P
    exact isClosed_closedBall.inter (contact_closed hf hg _)
  · intro P
    obtain ⟨x,hx,hP⟩ := P.property
    exact ⟨x,hx,show contact F G x ≤ P.val by rw [← hP]; exact he x⟩
  · intro P
    obtain ⟨x,hx,hP⟩ := P.property
    obtain ⟨A,hA,h⟩ := sup P
    constructor
    · rw [← contact_rank (G := G) hi x]
      exact Submodule.finrank_mono (show contact F G x ≤ P.val by rw [← hP]; exact he x)
    · exact (Submodule.finrank_mono h).trans ((graphMap A).finrank_range_le.trans_eq
        (by rw [finrank_prod,finrank_fin_fun,finrank_self]))
  · intro P x hx y hy
    obtain ⟨A,hA,h⟩ := sup P
    exact hb A hA x hx.1 y hy.1 (hx.2.trans h) (hy.2.trans h)
  · intro x hx
    refine ⟨⟨m x,⟨x,hx,rfl⟩⟩,⟨hx,he x⟩,?_⟩
    intro P hP hd
    apply Subtype.ext
    apply Submodule.eq_of_le_of_finrank_eq _ hd
    obtain ⟨y,_,hy⟩ := P.property
    have hxy : contact F G x ≤ m y := hy.symm ▸ hP.2
    change m x ≤ P.val
    rw [← hy]
    exact le_sInf (fun Q hQ => sInf_le (show Q ∈ D x from
      ⟨hQ.1,hxy.trans (sInf_le hQ)⟩))

theorem piece_exclusion : PieceExclusion := by
  intro n p hn
  obtain ⟨ε,hε,he,hs⟩ := small_dot (n+p)
  refine ⟨ε/4,by positivity,?_⟩
  rintro F G hf hg hi ⟨S,hS,hc⟩ ha
  apply contact_colors (by omega) hf hg hi S (contact_cover hf hg S hc)
  intro A hA x hx y hy hX hY
  obtain ⟨hfx,hgx⟩ := ha x hx
  obtain ⟨hfy,hgy⟩ := ha y hy
  have hb : ‖(2:ℝ) • (G x - G y)‖ < ε := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [norm_sub_le (G x) (G y)]
  have he' : (2:ℝ) • (G x - G y) = A.1 ((2:ℝ) • (F x - F y)) := by
    rw [graph_match _ _ hX,graph_match _ _ hY,add_sub_add_right_eq_sub,map_smul,map_sub]
  have hle := hs _ hb
  rw [he',hS A hA] at hle
  have hd := dot_small (by norm_num : (0:ℝ) < 1/8) hle
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hd
  let L := dropTail n p
  change ‖L (F x) - x‖ < ε/4 at hfx
  change ‖L (F y) - y‖ < ε/4 at hfy
  have hl : ‖L (F x) - L (F y)‖ ≤ ‖F x - F y‖ := by rw [← map_sub]; exact drop_norm _
  have hh : x - y = L (F x) - L (F y) - (L (F x) - x) + (L (F y) - y) := by abel
  rw [hh]
  apply lt_of_le_of_lt (norm_add_le _ _)
  linarith [norm_sub_le (L (F x) - L (F y)) (L (F x) - x)]

end Gromov.EqualMetrics.Normal
end
