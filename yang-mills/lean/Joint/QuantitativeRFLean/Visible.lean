import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace QRF.Visible
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (K : Submodule ℝ H) [K.HasOrthogonalProjection]

theorem test {x : H} (hx : x ∈ K) (z : H) :
    ⟪z,x⟫ = ⟪K.starProjection z,x⟫ := by
  have he := K.starProjection_inner_eq_zero z _ hx
  rwa [inner_sub_left,sub_eq_zero] at he

theorem silent (z : H) :
    (∀ x ∈ K, ⟪z,x⟫ = 0) ↔ K.starProjection z = 0 := by
  constructor
  · intro h
    have hh := h _ (K.starProjection_apply_mem z)
    rw [test K (K.starProjection_apply_mem z), inner_self_eq_zero] at hh
    exact hh
  · intro h x hx
    rw [test K hx,h,inner_zero_left]

theorem pythagoras (x y : H) (h : ⟪x,y-x⟫ = 0) :
    ‖y‖^2 = ‖x‖^2 + ‖y-x‖^2 := by
  have ht := norm_add_sq_real x (y-x)
  rw [h,add_sub_cancel] at ht
  linarith

theorem unit (z : H) (h : K.starProjection z ≠ 0) (t : ℝ) :
    ∃ x ∈ K, ⟪z,x⟫ = t ∧ ‖x‖^2 = t^2/‖K.starProjection z‖^2 ∧
      ∀ y ∈ K, ⟪z,y⟫ = t → ‖y‖^2 = ‖x‖^2 + ‖y-x‖^2 := by
  let c := t/‖K.starProjection z‖^2
  have hn := norm_ne_zero_iff.mpr h
  have hx := K.smul_mem c (K.starProjection_apply_mem z)
  have he : ⟪z,c • K.starProjection z⟫ = t := by
    rw [test K hx,real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hn)
  refine ⟨_,hx,he,?_,?_⟩
  · rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    unfold c
    field_simp
  · intro y hy ht
    apply pythagoras
    rw [real_inner_smul_left,← test K (K.sub_mem hy hx),inner_sub_right,ht,he,sub_self,mul_zero]

theorem nested (J : Submodule ℝ H) [J.HasOrthogonalProjection] (h : K ≤ J)
    (z : H) : ‖J.starProjection z‖^2 =
    ‖K.starProjection z‖^2 + ‖J.starProjection z - K.starProjection z‖^2 := by
  apply pythagoras
  have hx := K.starProjection_apply_mem z
  rw [real_inner_comm,inner_sub_left,← test J (h hx),← test K hx,sub_self]

theorem control {Y : Type*} (T : Y → H) (b : Y → ℝ)
    (u : Y) (fit : ∀ v, ⟪T v,K.starProjection (T u)⟫ = b v) :
    ‖K.starProjection (T u)‖^2 = b u ∧
      ∀ x ∈ K, (∀ v, ⟪T v,x⟫ = b v) →
       ‖x‖^2 = b u + ‖x - K.starProjection (T u)‖^2 := by
  have hx := K.starProjection_apply_mem (T u)
  have he := fit u
  rw [test K hx,real_inner_self_eq_norm_sq] at he
  refine ⟨he,?_⟩
  intro x hK hb
  rw [← he]
  apply pythagoras
  rw [← test K (K.sub_mem hK hx),inner_sub_right,hb,fit,sub_self]

theorem costDual {Y : Type*} (T : Y → H) (b : Y → ℝ)
    {x : H} (hx : x ∈ K) (fit : ∀ v, ⟪T v,x⟫ = b v) (v : Y) :
    2*b v - ‖K.starProjection (T v)‖^2 ≤ ‖x‖^2 := by
  have ht := norm_sub_sq_real (K.starProjection (T v)) x
  rw [← test K hx,fit] at ht
  linarith [sq_nonneg ‖K.starProjection (T v)-x‖]

#print axioms QRF.Visible.test
#print axioms QRF.Visible.silent
#print axioms QRF.Visible.pythagoras
#print axioms QRF.Visible.unit
#print axioms QRF.Visible.nested
#print axioms QRF.Visible.control
#print axioms QRF.Visible.costDual
end QRF.Visible
