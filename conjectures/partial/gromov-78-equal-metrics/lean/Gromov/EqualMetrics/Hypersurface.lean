module

public import Gromov.EqualMetrics.ShiftBounds
public import Gromov.EqualMetrics.CommonKernel

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Gromov.Lorentz Metric
variable {F G : Surface n}

lemma tangent_eq {F G : R n → R q} (h : EqualMetric (n := n) F G) (x u v : R n) :
    fderiv ℝ F x u ⬝ᵥ fderiv ℝ F x v = fderiv ℝ G x u ⬝ᵥ fderiv ℝ G x v := by
  have he (i j : Fin n) : fderiv ℝ F x (basisVector i) ⬝ᵥ fderiv ℝ F x (basisVector j) =
      fderiv ℝ G x (basisVector i) ⬝ᵥ fderiv ℝ G x (basisVector j) :=
    congrFun (congrFun (h (reflChart n) (show x ∈ (reflChart n).val.target from Set.mem_univ x)) i) j
  rw [← basis_sum u,← basis_sum v]
  simp only [map_sum,map_smul,sum_dotProduct,dotProduct_sum,smul_dotProduct,dotProduct_smul,he]

theorem hypersurface : HypersurfaceObstruction := by
  intro n hn
  obtain ⟨ε,hε,he,hs⟩ := small_dot (n+1)
  refine ⟨ε,hε,?_⟩
  intro F G hf hg hfi hgi hmetric h
  have p : Pair F G := ⟨hf,hg,hfi,hgi,tangent_eq hmetric⟩
  apply p.impossible hn
  intro x hx
  obtain ⟨hu,hv⟩ := h x (mem_closedBall_zero_iff.mpr hx)
  exact ⟨hu.trans_le he,hs (G x) hv⟩

lemma pair_zero {f g : R n → R q} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x u : R n) (ha : fderiv ℝ f x u = 0) (hb : fderiv ℝ g x u = 0) :
    fderiv ℝ (pairMap f g) x u = 0 := by
  have hd : Differentiable ℝ (pairMap f g) := by
    apply differentiable_pi.mpr
    intro i
    unfold pairMap
    split_ifs
    · exact differentiable_pi.mp hf _
    · exact differentiable_pi.mp hg _
  funext i
  rw [← coord_deriv hd]
  unfold pairMap
  split_ifs
  · rw [coord_deriv hf,ha]; rfl
  · rw [coord_deriv hg,hb]; rfl

theorem smooth_obstruction : SmoothObstruction := by
  intro n hn
  obtain ⟨ε,hε,he⟩ := hypersurface n hn
  refine ⟨ε,hε,?_⟩
  rintro ⟨F,G,hf,hg,hi,hm,ha⟩
  have hf' : ContDiff ℝ 2 F := (smoothMap_rn_iff.mp hf).of_le (by simp)
  have hg' : ContDiff ℝ 2 G := (smoothMap_rn_iff.mp hg).of_le (by simp)
  have hj (x u : R n) (hu : fderiv ℝ F x u = 0) (hv : fderiv ℝ G x u = 0) : u = 0 := by
    have hz := pair_zero (hf'.differentiable (by norm_num)) (hg'.differentiable (by norm_num)) x u hu hv
    have hi' : Function.Injective (fderiv ℝ (pairMap F G) x) :=
      hi.2 (reflChart n) x (Set.mem_univ _)
    exact hi' (hz.trans (map_zero _).symm)
  refine he F G hf' hg' ?_ ?_ hm ?_
  · intro x
    rw [injective_iff_map_eq_zero]
    exact fun u hu => hj x u hu (Folding.common_kernel hm x hu)
  · intro x
    rw [injective_iff_map_eq_zero]
    have hm' : EqualMetric (n := n) G F := fun c z hz => (hm c hz).symm
    exact fun u hu => hj x u (Folding.common_kernel hm' x hu) hu
  · intro x hx
    simpa using ha x hx

end Gromov.EqualMetrics.Normal
end
