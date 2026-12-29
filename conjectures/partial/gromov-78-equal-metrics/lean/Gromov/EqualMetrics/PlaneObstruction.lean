module

public import Gromov.EqualMetrics.ShiftEquations
public import Gromov.EqualMetrics.CriticalImage

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Set Metric
variable {p : ℕ}

def shiftSet (F G : R n → R q) (k : ℕ) :=
  {z : R n × R q | z ∈ unitCube n ×ˢ closedBall (0 : R q) (1/8) ∧
    condition F G z = 0 ∧ size (scalarForm F G z) ≤ k}

lemma shift_compact {F G : R n → R q} (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) (k : ℕ) :
    IsCompact (shiftSet F G k) :=
  ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
    ((isClosed_eq (condition_smooth hf hg).continuous continuous_const).inter
      ((size_closed k).preimage (scalar_continuous hf hg)))

lemma dot_small {t : R q} {r : ℝ} (hr : 0 < r) (ht : t ⬝ᵥ t < r^2) : ‖t‖ < r := by
  apply (pi_norm_lt_iff hr).mpr
  intro i
  have hh : t i * t i < r^2 := lt_of_le_of_lt (Finset.single_le_sum (f := fun j => t j * t j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)) ht
  rw [Real.norm_eq_abs,abs_lt]
  constructor <;> nlinarith

lemma drop_norm (v : R (n+p)) : ‖dropTail n p v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i => norm_le_pi_norm v (Fin.castAdd p i)

lemma center_distance (F : R n → R (n+p)) (x : R n) {t : R (n+p)}
    (ht : t ∈ closedBall (0 : R (n+p)) (1/8)) (hf : ‖dropTail n p (F x) - x‖ < 1/8) :
    ‖center F (x,t) - x‖ < 1/4 := by
  have h := (drop_norm (n := n) (p := p) t).trans (mem_closedBall_zero_iff.mp ht)
  change ‖dropTail n p (F x - t) - x‖ < _
  rw [map_sub,sub_right_comm]
  exact (norm_sub_le _ _).trans_lt (by linarith)

variable {F G : R n → R (n+p)}

lemma Pair.shift_image (P : Pair F G) (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G)
    (he : ∀ x ∈ unitCube n, ‖dropTail n p (F x) - x‖ < 1/8 ∧ G x ⬝ᵥ G x < (1/8:ℝ)^2) :
    ball (0 : R n) (1/4) ⊆ center F '' shiftSet F G (2*p*(p+1)) := by
  let A := shiftSet F G (2*p)
  have hn : ∀ x ∈ unitCube n, ∃ t, (x,t) ∈ A := by
    intro x hx
    obtain ⟨t,ht,hu,hv⟩ := (P.flat x).shift (G x)
    have ht' := dot_small (by norm_num : (0:ℝ) < 1/8) (ht.trans_lt (he x hx).2)
    exact ⟨t,⟨hx,mem_closedBall_zero_iff.mpr ht'.le⟩,hu,show size (difference (curvatureMap F G x)
      (t,G x)) ≤ 2*p by omega⟩
  intro y hy
  obtain ⟨x,hx,t,ht,hv,hc⟩ := graph_ball (center_smooth hf).continuous
    (shift_compact hf hg (2*p)) hn (fun z hz => hz.1.2)
    (fun x hx _ ht => center_distance F x ht (he x hx).1) y hy
  obtain ⟨hu,hr⟩ := average_size (B := curvatureMap F G x) (P.flat x).inj (G x)
    (k := 2*p) (S := {s | (x,s) ∈ A}) (fun s hs => hs.2) hv
  rw [show n+p+1-n = p+1 by omega] at hr
  exact ⟨(x,t),⟨⟨hx,ht⟩,hu,hr⟩,hc⟩

lemma Pair.shift_bound (P : Pair F G) (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G)
    {k : ℕ} (hi : (interior (center F '' shiftSet F G k)).Nonempty) : n ≤ p+k := by
  obtain ⟨z,hz,ho⟩ := regular_fiber _ le_rfl isOpen_univ (subset_univ _) (shift_compact hf hg k)
    (center_smooth hf).contDiffOn (condition_smooth hf hg).contDiffOn (fun z hz => hz.2.1) hi
  have hh := coverage_bound _ (left_surj _ (P.flat z.1).inj) (dropTail n p).toLinearMap
    (scalarForm F G z) (fun v => by
      obtain ⟨w,hw,hd⟩ := ho v
      rw [center_deriv hf] at hw
      exact ⟨fderiv ℝ F z.1 w.1 - w.2,hw,⟨w.1,(P.condition_deriv hf hg z w hd).symm⟩⟩)
  have hl : size (scalarForm F G z) ≤ k := hz.2.2
  omega

theorem plane_exclusion : PlaneExclusion := by
  intro n p hn
  obtain ⟨ε,hε,he,hs⟩ := small_dot (n+p)
  refine ⟨ε,hε,?_⟩
  intro F G hf hg hfi hgi hmetric h
  have P : Pair F G :=
    ⟨hf.of_le (by simp),hg.of_le (by simp),hfi,hgi,tangent_eq hmetric⟩
  have hi := P.shift_image hf hg (fun x hx =>
    ⟨(h x hx).1.trans_le he,hs (G x) (h x hx).2⟩)
  exact hn.not_ge (P.shift_bound hf hg
    ⟨0,mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _ (by norm_num)) hi)⟩)

end Gromov.EqualMetrics.Normal
end
