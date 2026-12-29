module

public import Gromov.EqualMetrics.RulingHeight

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Metric Set

lemma normal_smooth {F : R n → R (n+1)} (hf : ContDiff ℝ ∞ F)
    (hi : ∀ x, Function.Injective (fderiv ℝ F x)) : ContDiff ℝ ∞ (normal F) := by
  let v := fun x => minorVec (fderiv ℝ F x)
  have hv : ContDiff ℝ ∞ v := by
    apply contDiff_pi.mpr
    intro i
    unfold v minorVec
    simp only [Matrix.det_apply', Matrix.of_apply]
    have h := hf.fderiv_right (m := ∞) (by simp)
    fun_prop
  have hdot : ContDiff ℝ ∞ (fun x => v x ⬝ᵥ v x) := by
    unfold dotProduct
    fun_prop
  exact ((hdot.sqrt (fun x => (dot_pos (minor_ne (hi x))).ne')).inv
    (fun x => (Real.sqrt_pos.mpr (dot_pos (minor_ne (hi x)))).ne')).smul hv

variable {F G : R 2 → R 3} {x : R 2}

lemma Pair.ruling (p : Pair F G) (hn : ¬ Function.Injective (fderiv ℝ (normal G) x)) :
    ∃ e : R 3, e ⬝ᵥ e = 1 ∧ normal G x ⬝ᵥ e = 0 ∧
      ∀ w, e ⬝ᵥ fderiv ℝ (normal G) x w = 0 := by
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨v,hv,hv'⟩ := hn
  let z := fderiv ℝ G x v
  have hz : z ≠ 0 := fun h => hv' (p.gi x (h.trans (map_zero _).symm))
  let a := (Real.sqrt (z ⬝ᵥ z))⁻¹
  refine ⟨a • z,?_,?_,?_⟩
  · have hp := dot_pos hz
    unfold a
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← mul_inv,
      ← sq,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  · unfold z
    rw [dotProduct_smul,perp,smul_zero]
  · intro w
    have hh := normal_tan p.cg p.gi x v w
    rw [hv,dotProduct_zero] at hh
    unfold z
    rw [smul_dotProduct,normal_tan p.cg p.gi,show shape G x w v = shape G x v w by
      unfold shape; rw [hess_sym p.cg],← hh,smul_zero]

lemma Pair.tangent_vector (p : Pair F G) {e : R 3}
    (hn : normal G x ⬝ᵥ e = 0) (hd : ∀ w, e ⬝ᵥ fderiv ℝ (normal G) x w = 0) :
    ∃ v, fderiv ℝ G x v = e ∧ fderiv ℝ (normal G) x v = 0 := by
  obtain ⟨v,a,he⟩ := frame_coords (p.gi x) e
  have ha : a = 0 := by
    rw [he,dotProduct_add,perp,dotProduct_smul,unit (p.gi x),smul_eq_mul,mul_one,zero_add] at hn
    exact hn
  rw [ha,zero_smul,add_zero] at he
  refine ⟨v,he.symm,?_⟩
  have ht (w : R 2) : fderiv ℝ G x w ⬝ᵥ fderiv ℝ (normal G) x v = 0 := by
    rw [normal_tan p.cg p.gi,show shape G x v w = shape G x w v by
      unfold shape; rw [hess_sym p.cg],← normal_tan p.cg p.gi,← he,hd]
  obtain ⟨w,b,hw⟩ := frame_coords (p.gi x) (fderiv ℝ (normal G) x v)
  apply dotProduct_self_eq_zero.mp
  nth_rw 1 [hw]
  rw [add_dotProduct,ht,smul_dotProduct,normal_orth p.cg p.gi,smul_zero,zero_add]

lemma tangent_ratio {A : R 2 →L[ℝ] R 3} {L : R 2 →L[ℝ] ℝ}
    (hn : L ≠ 0) (h : ∀ v, L v = 0 → A v = 0) :
    ∃ W, (∀ v, A v = L v • W) ∧ ∃ w, W = A w := by
  obtain ⟨w,hw⟩ := unit_direction hn
  refine ⟨A w,fun v => ?_,w,rfl⟩
  have he := h (v - L v • w) (by rw [map_sub,map_smul,hw,smul_eq_mul,mul_one,sub_self])
  rw [map_sub,map_smul] at he
  exact sub_eq_zero.mp he

end Gromov.EqualMetrics.Normal
end
