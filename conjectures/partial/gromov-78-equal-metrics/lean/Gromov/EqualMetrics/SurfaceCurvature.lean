module

public import Gromov.EqualMetrics.RulingDirection

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Metric Set
variable {F G : R 2 → R 3}

lemma Close.planar (h : Close F G) (p : Pair F G)
    (hz : ∀ a ∈ ball (0 : R 2) (1/8), fderiv ℝ (normal G) a = 0) : False := by
  let K := closedBall (0 : R 2) (1/16)
  have hk : K ⊆ unitCube 2 := closedBall_subset_closedBall (by norm_num)
  have h0 : (0 : R 2) ∈ ball (0 : R 2) (1/8) := mem_ball_self (by norm_num)
  have h0' : (0 : R 2) ∈ K := mem_closedBall_self (by norm_num)
  have hn : ¬ Function.Injective (fderiv ℝ (normal G) 0) := by
    rw [hz 0 h0]
    intro he
    exact one_ne_zero (α := R 2) (he (a₁ := 1) (a₂ := 0) rfl)
  obtain ⟨e,he,hne,_⟩ := p.ruling hn
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall _ _).exists_isMaxOn
    (show K.Nonempty from ⟨0,h0'⟩) (height_continuous p e).continuousOn
  have hh := h.interior he (hk hx) (hk h0') (hm h0')
  rw [norm_zero] at hh
  have hu : x ∈ ball (0 : R 2) (1/8) := mem_ball_zero_iff.mpr (by linarith)
  have hw : normal G x = normal G 0 :=
    isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
      (normal_diff p.cg p.gi).differentiableOn hz hu h0
  obtain ⟨v,hv,_⟩ := p.tangent_vector (x := x) (e := e) (hw.symm ▸ hne)
    (by intro w; rw [hz x hu]; exact dotProduct_zero _)
  let c (t : ℝ) := x + t • v
  have hc : c 0 = x := by simp [c]
  apply h.no_peak p he (hk hx) hm hv hc (line_deriv x v 0)
  have hxn : K ∈ 𝓝 x := closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr (by linarith))
  rw [← hc] at hxn
  exact (line_deriv x v 0).continuousAt hxn

lemma Close.level (h : Close F G) (p : Pair F G) (hg : ContDiff ℝ ∞ G)
    (hz : ∀ x ∈ ball (0 : R 2) 1, ¬ Function.Injective (fderiv ℝ (normal G) x))
    (i : Fin 3) {z : R 2} (hz' : z ∈ ball (0 : R 2) (1/8))
    (hne : fderiv ℝ (fun x => normal G x i) z ≠ 0) : False := by
  let N := normal G
  let g (x : R 2) := N x i
  have hN : ContDiff ℝ ∞ N := normal_smooth hg p.gi
  have hG : ContDiff ℝ ∞ g := contDiff_pi.mp hN i
  have dN := hN.differentiable (by simp)
  have coord (y w : R 2) : fderiv ℝ g y w = fderiv ℝ N y w i := coord_deriv dN y w i
  have ker (y : R 2) (hy : y ∈ ball (0 : R 2) 1) (hn : fderiv ℝ g y ≠ 0) :
      ∀ w, fderiv ℝ g y w = 0 → fderiv ℝ N y w = 0 :=
    rank_one_kernel (hz y hy) hn (fun w hw => by rw [coord,hw]; rfl)
  obtain ⟨a,ha,hr⟩ := regular_level hG hz' isOpen_ball hne
  have hu : a ∈ ball (0 : R 2) 1 := ball_subset_ball (by norm_num) ha
  have hr' := hr a (ball_subset_closedBall hu) rfl
  obtain ⟨W,hw,w,hw'⟩ := tangent_ratio hr' (ker a hu hr')
  obtain ⟨e,he,he',hew⟩ := p.ruling (hz a hu)
  have heW : e ⬝ᵥ W = 0 := hw' ▸ hew w
  let K := unitCube 2 ∩ {y | N y = N a} ∩ {y | ∀ u, fderiv ℝ N y u = fderiv ℝ g y u • W}
  have hc : IsCompact K := by
    apply IsCompact.inter_right ((isCompact_closedBall _ _).inter_right
      (isClosed_eq hN.continuous continuous_const))
    simp only [Set.ofPred_forall]
    have hn' := hN.continuous_fderiv (by simp)
    have hg' := hG.continuous_fderiv (by simp)
    exact isClosed_iInter (fun u => isClosed_eq (by fun_prop) (by fun_prop))
  have hak : a ∈ K := ⟨⟨ball_subset_closedBall hu,rfl⟩,hw⟩
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn ⟨a,hak⟩ (height_continuous p e).continuousOn
  have hb : x ∈ ball (0 : R 2) 1 := mem_ball_zero_iff.mpr (by
    linarith [h.interior he hx.1.1 hak.1.1 (hm hak),mem_ball_zero_iff.mp ha])
  have hnx : normal G x = normal G a := hx.1.2
  obtain ⟨v,hv,hv'⟩ := p.tangent_vector (x := x) (e := e) (by rw [hnx,he']) (by
    intro u
    rw [show fderiv ℝ (normal G) x u = _ from hx.2 u,dotProduct_smul,heW,smul_zero])
  have hnv : fderiv ℝ g x v = 0 := by rw [coord,hv']; rfl
  have hnr := hr x hx.1.1 (congrFun hnx i)
  have hn : ∀ᶠ y in 𝓝 x, ∀ w, fderiv ℝ g y w = 0 → fderiv ℝ N y w = 0 := by
    filter_upwards [isOpen_ball.mem_nhds hb,
      (hG.continuous_fderiv (by simp)).continuousAt.eventually (isOpen_ne.mem_nhds hnr)]
      with y hy hy' using ker y hy hy'
  obtain ⟨c,hc',hd,ht⟩ := fixed_velocity dN hG hnr hn hx.2 hnv
  apply h.no_peak p he hx.1.1 hm hv hc' hd
  have hct : Tendsto c (𝓝 0) (𝓝 x) := by rw [← hc']; exact hd.continuousAt
  filter_upwards [ht,hct.eventually (isOpen_ball.mem_nhds hb)] with t ht' hbt
  exact ⟨⟨ball_subset_closedBall hbt,ht'.1.trans hx.1.2⟩,ht'.2⟩

theorem surface_curvature : SurfaceCurvature := by
  refine ⟨tolerance,by unfold tolerance; positivity,?_⟩
  intro F G hf hg hfi hgi hmetric h
  have p : Pair F G :=
    ⟨hf.of_le (by simp),hg.of_le (by simp),hfi,hgi,tangent_eq hmetric⟩
  change Close F G at h
  by_contra! hz
  apply h.planar p
  intro z hz'
  apply ContinuousLinearMap.ext
  intro v
  funext i
  have he : fderiv ℝ (fun x => normal G x i) z = 0 := by
    by_contra hne
    exact h.level p hg hz i hz' hne
  change fderiv ℝ (normal G) z v i = 0
  rw [← coord_deriv (normal_diff p.cg p.gi),he]
  rfl

end Gromov.EqualMetrics.Normal
end
