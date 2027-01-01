import Visible
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace QRF.Duality
variable {U H Y : Type*} [AddCommGroup U] [Module ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem factor [CompleteSpace H] (D : U →ₗ[ℝ] H) (f : U →ₗ[ℝ] ℝ)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ u, |f u| ≤ c * ‖D u‖) :
    ∃ g : H →L[ℝ] ℝ, ‖g‖ ≤ c ∧ ∀ u, g (D u) = f u := by
  let S := (LinearMap.range D).topologicalClosure
  have hs : IsClosed (S : Set H) := (LinearMap.range D).isClosed_topologicalClosure
  let : CompleteSpace S := hs.completeSpace_coe
  let j := D.codRestrict S (fun x =>
    (LinearMap.range D).le_topologicalClosure (LinearMap.mem_range_self D x))
  have hd : DenseRange j := by
    intro x
    rw [closure_subtype]
    have he : Subtype.val '' Set.range j = Set.range D := by
      rw [← Set.range_comp]
      rfl
    rw [he]
    exact x.property
  have hb (u : U) : ‖f u‖ ≤ c*‖j u‖ := by rw [Real.norm_eq_abs]; exact h u
  let T := f.extendOfNorm j
  refine ⟨T.comp S.orthogonalProjectionOnto,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ hc
    intro x
    exact (LinearMap.norm_extendOfNorm_apply_le hd c hb _).trans
      (mul_le_mul_of_nonneg_left (S.norm_orthogonalProjectionOnto_apply_le x) hc)
  · intro u
    have hj : S.orthogonalProjectionOnto (D u) = j u := by
      apply Subtype.ext
      exact Submodule.starProjection_eq_self_iff.mpr (j u).property
    rw [ContinuousLinearMap.comp_apply,hj]
    exact LinearMap.extendOfNorm_eq hd ⟨c,hb⟩ u

theorem defect (D : U →ₗ[ℝ] H) (J : U →ₗ[ℝ] Y) (R : Y → H)
    {c θ : ℝ} (hc : 0 ≤ c) (bound : ∀ y, ‖R y‖ ≤ c*‖y‖)
    (err : ∀ u, ‖J u‖^2 - ⟪R (J u),D u⟫ ≤ θ*‖J u‖^2) (u : U) :
    (1-θ)*‖J u‖ ≤ c*‖D u‖ := by
  by_cases hv : ‖J u‖ = 0
  · rw [hv,mul_zero]; exact mul_nonneg hc (norm_nonneg _)
  have hh := (real_inner_le_norm (R (J u)) (D u)).trans
    (mul_le_mul_of_nonneg_right (bound (J u)) (norm_nonneg _))
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))
  nlinarith only [hh,err u]

variable [CompleteSpace H]
theorem equivalence (D : U →ₗ[ℝ] H) (J : U →ₗ[ℝ] Y) {c : ℝ} (hc : 0 ≤ c) :
    (∀ u, ‖J u‖ ≤ c*‖D u‖) ↔
      ∀ y, ∃ v : H, ‖v‖ ≤ c*‖y‖ ∧ ∀ u, ⟪v,D u⟫ = ⟪y,J u⟫ := by
  constructor
  · intro h y
    let f : U →ₗ[ℝ] ℝ := ((innerSL ℝ y).toLinearMap).comp J
    have hb (u : U) : |f u| ≤ c*‖y‖*‖D u‖ := by
      change |⟪y,J u⟫| ≤ _
      rw [mul_comm c, mul_assoc]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h u) (norm_nonneg _))
    obtain ⟨g,hg,hf⟩ := factor D f (mul_nonneg hc (norm_nonneg _)) hb
    refine ⟨(InnerProductSpace.toDual ℝ H).symm g,?_,?_⟩
    · rwa [LinearIsometryEquiv.norm_map]
    · intro u
      rw [InnerProductSpace.toDual_symm_apply]
      exact hf u
  · intro h u
    by_cases hv : ‖J u‖=0
    · rw [hv]; exact mul_nonneg hc (norm_nonneg _)
    obtain ⟨v,hv',he⟩ := h (J u)
    have hh := (real_inner_le_norm v (D u)).trans
      (mul_le_mul_of_nonneg_right hv' (norm_nonneg _))
    rw [he,real_inner_self_eq_norm_sq] at hh
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))
    nlinarith only [hh]

#print axioms QRF.Duality.factor
#print axioms QRF.Duality.defect
#print axioms QRF.Duality.equivalence
end QRF.Duality
