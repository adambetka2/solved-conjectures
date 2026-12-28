module

public import ControlledCurvature.CompactQuotient
public import ControlledCurvature.GlideMetric

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

namespace Obstruction

open Metric Gromov.LocalDecomp.Decomp75 Gromov.Curved

private lemma small_translation {t : ℤ} {x y : ℝ} (h : dist y x < 1)
    (he : y = x + t) : t = 0 := by
  rw [Real.dist_eq,he,add_sub_cancel_left] at h
  have hn : |t| < 1 := by exact_mod_cast h
  rw [abs_lt] at hn
  omega

lemma no_small_motion (n : Index) (x : Space) (h : dist (motion n x) x < 1) : n = 0 := by
  have hh (i : Fin 5) : dist (motion n x i) (x i) < 1 := (dist_le_pi_dist _ _ i).trans_lt h
  have h0 := small_translation (t := n 0) (hh 0) rfl
  have h1 := small_translation (t := n 1) (hh 1) rfl
  have hs : sign n = 1 := by simp [sign,h0,parity]
  have h2 := small_translation (t := n 2) (hh 2) (by simp [motion,hs])
  have h3 := small_translation (t := n 3) (hh 3) (by simp [motion,hs])
  have h4 := small_translation (t := n 4) (hh 4) (by simp [motion,hs,h2,h3])
  funext i
  fin_cases i <;> assumption

theorem projection_injective (x : Space) : InjOn project (ball x (1/2)) := by
  rintro a ha b hb he
  obtain ⟨n,rfl⟩ := project_eq.mp he
  rw [mem_ball,dist_comm] at ha
  rw [mem_ball] at hb
  have h0 := no_small_motion n a ((dist_triangle _ x _).trans_lt (by linarith))
  rw [h0,motion_zero]

def localLift (x : Space) : OpenPartialHomeomorph Source Space :=
  (OpenPartialHomeomorph.ofContinuousOpen
    (Set.InjOn.toPartialEquiv project (ball x (1/2)) (projection_injective x))
    projection_quotient.continuous.continuousOn projection_open isOpen_ball).symm

lemma lift_symm (x : Space) : (localLift x).symm = (project : Space → Source) := rfl

instance sourceCharts : ChartedSpace Space Source where
  atlas := range localLift
  chartAt p := localLift (Quotient.out p)
  mem_chart_source p :=
    ⟨Quotient.out p,mem_ball_self (by norm_num : (0:ℝ) < 1/2),Quotient.out_eq p⟩
  chart_mem_atlas p := ⟨Quotient.out p,rfl⟩

lemma transition (a b x : Space) (hx : x ∈ ((localLift a).symm.trans (localLift b)).source) :
    ∃ n : Index, (localLift a).symm.trans (localLift b) =ᶠ[𝓝 x] motion n := by
  have hp : project x ∈ (localLift b).source := hx.2
  have he : project ((localLift b) (project x)) = project x := (localLift b).left_inv hp
  obtain ⟨n,hn⟩ := project_eq.mp he.symm
  have hs : motion n x ∈ (localLift b).target := hn.symm ▸ (localLift b).map_source hp
  refine ⟨n,?_⟩
  filter_upwards [((motion_smooth n).continuous.continuousAt (x := x))
    ((localLift b).open_target.mem_nhds hs)] with y hy
  change localLift b (project y) = motion n y
  rw [← project_motion n y]
  exact (localLift b).right_inv hy

instance sourceSmooth : IsManifold 𝓘(ℝ, Space) ∞ Source where
  compatible := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    refine mem_groupoid_of_pregroupoid.mpr ⟨?_,?_⟩
    · intro x hx
      obtain ⟨n,he⟩ := transition a b x hx.1
      exact ((motion_smooth n).contDiffAt.congr_of_eventuallyEq he).contDiffWithinAt
    intro x hx
    have hh : x ∈ ((localLift b).symm.trans (localLift a)).source := by
      simpa [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.trans_target] using hx.1
    obtain ⟨n,he⟩ := transition b a x hh
    exact ((motion_smooth n).contDiffAt.congr_of_eventuallyEq he).contDiffWithinAt

def sourceMetric : Tensors 5 Source := fun _ => contactMetric

lemma inverse_chart (c : Chart 5 Source) : c.val.symm = (project : Space → Source) := by
  obtain ⟨_,a,rfl⟩ := c
  rfl

theorem source_riemannian : RiemannianTensor sourceMetric := by
  refine ⟨⟨fun _ => contact_regular.smooth.contDiffOn,fun _ x _ => contact_regular.sym x,?_⟩,?_⟩
  · rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ x hx hd i j
    obtain ⟨n,he⟩ := transition a b x ⟨hx,hd⟩
    have hf : localLift b ∘ (localLift a).symm =ᶠ[𝓝 x] motion n := he
    have hh : localLift b ((localLift a).symm x) = motion n x := hf.self_of_nhds
    simp only [sourceMetric,J,hf.fderiv_eq,(motion_deriv n _).fderiv,hh]
    have hm := metric_motion n x (basisVector i) (basisVector j)
    have h' : contract (contactMetric x) (basisVector i) (basisVector j) =
        contactMetric x i j := by simp [contract,basisVector,Pi.single_apply]
    rw [h'] at hm
    rw [← hm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  intro c x hx v hv
  unfold sourceMetric
  apply lt_of_lt_of_eq (metric_positive x v hv)
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Obstruction

end Gromov.Controlled
end
