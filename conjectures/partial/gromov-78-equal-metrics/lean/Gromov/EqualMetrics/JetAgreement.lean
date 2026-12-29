module

public import Gromov.EqualMetrics.RadicalGraph

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Set Metric
variable {F G : R n → R q}

lemma preserve_dot {A : R q →ₗ[ℝ] R q} (h : ∀ u, A u ⬝ᵥ A u = u ⬝ᵥ u) (x y : R q) :
    A x ⬝ᵥ A y = x ⬝ᵥ y := by
  have he := h (x+y)
  rw [map_add,add_dotProduct,dotProduct_add,dotProduct_add,add_dotProduct,dotProduct_add,
    dotProduct_add,dotProduct_comm (A y) (A x),dotProduct_comm y x] at he
  linarith [h x,h y]

lemma jet_shift (x : R n) (hx : x ∈ unitCube n) (hG : G x ⬝ᵥ G x < (1/8:ℝ)^2)
    {A : R q →ₗ[ℝ] R q} (h : ∀ u, A u ⬝ᵥ A u = u ⬝ᵥ u)
    (h₁ : ∀ v, A (fderiv ℝ F x v) = fderiv ℝ G x v)
    (h₂ : ∀ v w, A (hess F x v w) = hess G x v w) :
    ∃ t, (x,t) ∈ shiftSet F G 0 := by
  have hi : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact dotProduct_self_eq_zero.mp ((h v).symm.trans (by rw [hv,zero_dotProduct]))
  obtain ⟨t,ht⟩ := LinearMap.surjective_of_injective hi (G x)
  have he : t ⬝ᵥ t < (1/8:ℝ)^2 := by rw [← h t,ht]; exact hG
  refine ⟨t,⟨hx,mem_closedBall_zero_iff.mpr (dot_small (by norm_num) he).le⟩,?_,?_⟩
  · ext i
    rw [condition_apply]
    change t ⬝ᵥ fderiv ℝ F x (basisVector i) - G x ⬝ᵥ fderiv ℝ G x (basisVector i) = 0
    rw [← h₁,← ht,preserve_dot h,sub_self]
  · have hs : scalarForm F G (x,t) = 0 := by
      apply LinearMap.ext
      intro u
      funext i
      rw [scalar_apply]
      change t ⬝ᵥ hess F x u (basisVector i) - G x ⬝ᵥ hess G x u (basisVector i) = 0
      rw [← h₂,← ht,preserve_dot h,sub_self]
    rw [size,LinearMap.range_eq_bot.mpr hs,finrank_bot]

lemma no_zero_shifts {p : ℕ} (hn : p < n) {F G : R n → R (n+p)}
    (P : Pair F G) (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G)
    (he : ∀ x ∈ unitCube n, ‖dropTail n p (F x) - x‖ < 1/8)
    (hu : ∀ x ∈ unitCube n, ∃ t, (x,t) ∈ shiftSet F G 0) : False := by
  have hi : ball (0 : R n) (1/4) ⊆ center F '' shiftSet F G 0 := by
    intro y hy
    obtain ⟨x,hx,t,ht,hv,hc⟩ := graph_ball (center_smooth hf).continuous
      (shift_compact hf hg 0) hu (fun z hz => hz.1.2)
      (fun x hx _ ht => center_distance F x ht (he x hx)) y hy
    obtain ⟨hu',hr⟩ := average_size (B := curvatureMap F G x) (P.flat x).inj (G x)
      (k := 0) (S := {s | (x,s) ∈ shiftSet F G 0}) (fun s hs => hs.2) hv
    rw [zero_mul] at hr
    exact ⟨(x,t),⟨⟨hx,ht⟩,hu',hr⟩,hc⟩
  exact hn.not_ge (P.shift_bound hf hg
    ⟨0,mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _ (by norm_num)) hi)⟩)

theorem jet_exclusion : JetExclusion := by
  intro n p hn
  obtain ⟨ε,hε,hs⟩ := cube_data n p
  refine ⟨ε,hε,?_⟩
  intro F G hf hg hfi hgi hmetric hj h
  have P : Pair F G :=
    ⟨hf.of_le (by simp),hg.of_le (by simp),hfi,hgi,tangent_eq hmetric⟩
  have hd := hs F G h
  apply no_zero_shifts hn P hf hg (fun x hx => (hd x hx).1)
  intro x hx
  obtain ⟨A,hA,h₁,h₂⟩ := hj x hx
  exact jet_shift x hx (hd x hx).2 hA h₁ h₂

end Gromov.EqualMetrics.Normal
end
