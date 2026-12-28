module

public import ControlledCurvature.RadialMaximum
public import ControlledCurvature.ShapeForms

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

variable {q : ℕ} {F : R 2 → Eucl q} {x : R 2}

def direction (s t : ℝ) : R 2 := s • basisVector 0 + t • basisVector 1

lemma direction_dot (s t : ℝ) : direction s t ⬝ᵥ direction s t = s^2+t^2 := by
  simp [direction,dotProduct,Fin.sum_univ_two,basisVector,Pi.single_apply,sq]

def form (F : R 2 → Eucl q) (x : R 2) (u v : R 2) : Eucl q :=
  ‖F x‖ • field (field F v) u x

lemma FlatAt.quadratic_form (h : FlatAt F x) (w : Eucl q) (s t : ℝ) :
    ⟪w,form F x (direction s t) (direction s t)⟫_ℝ =
      quadratic ⟪w,form F x (basisVector 0) (basisVector 0)⟫_ℝ
        ⟪w,form F x (basisVector 0) (basisVector 1)⟫_ℝ
        ⟪w,form F x (basisVector 1) (basisVector 1)⟫_ℝ s t := by
  have hs := h.self_of_nhds.1
  have ha (A B : R 2 →L[ℝ] Eucl q) (u : R 2) : (A+B) u = A u + B u := rfl
  have hm (r : ℝ) (A : R 2 →L[ℝ] Eucl q) (u : R 2) : (r • A) u = r • A u := rfl
  simp only [form,field_field hs,direction,map_add,map_smul,ha,hm,inner_add_right,
    real_inner_smul_right,quadratic]
  rw [hs.isSymmSndFDerivAt (by simp) (basisVector 1) (basisVector 0)]
  ring

lemma FlatAt.form_normal (h : FlatAt F x) (u v w : R 2) :
    ⟪form F x u v, field F w x⟫_ℝ = 0 := by
  rw [form,real_inner_smul_left,h.normal,mul_zero]

theorem surface_bound {G : R 2 → Eucl 4} (h : FlatAt G x)
    (hm : ∀ y, ‖G y‖ ≤ ‖G x‖) {K : ℝ}
    (hk : ∀ v, ⟪field (field G v) v x,field (field G v) v x⟫_ℝ ≤ K^2*(v ⬝ᵥ v)^2) :
    2 ≤ (‖G x‖ * K)^2 := by
  let i : R 2 := basisVector 0
  let j : R 2 := basisVector 1
  have hii : i ⬝ᵥ i = 1 := by simp [i,basisVector]
  have hjj : j ⬝ᵥ j = 1 := by simp [j,basisVector]
  have hij : i ⬝ᵥ j = 0 := by simp [i,j,basisVector]
  have hn : G x ≠ 0 := by
    intro he
    have H := (h.radial hm i).2
    rw [he,inner_zero_left,hii] at H
    norm_num at H
  let n : Eucl 4 := -(‖G x‖⁻¹ • G x)
  have hn₁ : ⟪n,n⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq]
    have hn' : ‖n‖ = 1 := by
      rw [show n = -(‖G x‖⁻¹ • G x) from rfl,norm_neg,norm_smul,Real.norm_of_nonneg
        (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
    rw [hn',one_pow]
  have hno (u : R 2) : ⟪n,field G u x⟫_ℝ = 0 := by
    simp [n,real_inner_smul_left,(h.radial hm u).1]
  have he := h.self_of_nhds.2
  obtain ⟨p,hp⟩ := normal_frame ((he i i).trans hii) ((he j j).trans hjj)
    hn₁ ((he i j).trans hij) (hno i) (hno j)
  have hG : ⟪form G x i i,form G x j j⟫_ℝ = ⟪form G x i j,form G x i j⟫_ℝ := by
    simp only [form,real_inner_smul_left,real_inner_smul_right,h.gauss i j]
  rw [hp _ _ (h.form_normal i i i) (h.form_normal i i j),
    hp _ _ (h.form_normal i j i) (h.form_normal i j j)] at hG
  apply shape_bound hG
  · intro s t
    rw [← h.quadratic_form,← direction_dot]
    have hx := (h.radial hm (direction s t)).2
    rw [form,real_inner_smul_right]
    change _ ≤ ‖G x‖ * ⟪-(‖G x‖⁻¹ • G x),_⟫_ℝ
    rw [inner_neg_left,real_inner_smul_left,mul_neg,← mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn),one_mul]
    linarith
  · intro s t
    rw [← h.quadratic_form,← h.quadratic_form,← direction_dot s t,sq ⟪n,_⟫_ℝ,sq ⟪p,_⟫_ℝ,
      ← hp _ _ (h.form_normal _ _ i) (h.form_normal _ _ j)]
    rw [form,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,
      mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hk _) (sq_nonneg _)

end Gromov.Controlled
end
