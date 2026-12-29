module

public import Gromov.EqualMetrics.NormalFrame
public import Gromov.EqualMetrics.MetricGauss

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

abbrev Surface (n : ℕ) := R n → R (n+1)
section Jets
variable {F G : R n → R q}

structure Pair (F G : R n → R q) : Prop where
  cf : ContDiff ℝ 2 F
  cg : ContDiff ℝ 2 G
  fi : ∀ x, Function.Injective (fderiv ℝ F x)
  gi : ∀ x, Function.Injective (fderiv ℝ G x)
  gram : ∀ x u v, fderiv ℝ F x u ⬝ᵥ fderiv ℝ F x v = fderiv ℝ G x u ⬝ᵥ fderiv ℝ G x v

abbrev hess (F : R n → R q) (x u v : R n) := fderiv ℝ (fderiv ℝ F) x u v

def shape (F : Surface n) (x u v : R n) := normal F x ⬝ᵥ hess F x u v

lemma along (hf : ContDiff ℝ 2 F) (v : R n) :
    ContDiff ℝ 1 (fun y => fderiv ℝ F y v) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma along_d (hf : ContDiff ℝ 2 F) (v : R n) :
    Differentiable ℝ (fun y => fderiv ℝ F y v) :=
  (along hf v).differentiable one_ne_zero

lemma along_apply (hf : ContDiff ℝ 2 F) (x u v : R n) :
    fderiv ℝ (fun y => fderiv ℝ F y v) x u = hess F x u v := by
  rw [fderiv_clm_apply (dframe hf x) (differentiableAt_const v),fderiv_fun_const]
  change fderiv ℝ F x 0 + hess F x u v = _
  rw [map_zero,zero_add]

lemma hess_sym (hf : ContDiff ℝ 2 F) (x u v : R n) : hess F x u v = hess F x v u :=
  second_derivative_symmetric (fun y => (hf.differentiable (by norm_num) y).hasFDerivAt)
    (dframe hf x).hasFDerivAt u v

lemma Pair.first (p : Pair F G) (x u v w : R n) :
    fderiv ℝ F x v ⬝ᵥ hess F x u w + fderiv ℝ F x w ⬝ᵥ hess F x u v =
    fderiv ℝ G x v ⬝ᵥ hess G x u w + fderiv ℝ G x w ⬝ᵥ hess G x u v := by
  have he := dot_deriv (along_d p.cf v) (along_d p.cf w) x u
  rw [show (fun y => fderiv ℝ F y v ⬝ᵥ fderiv ℝ F y w) =
    (fun y => fderiv ℝ G y v ⬝ᵥ fderiv ℝ G y w) from funext (fun y => p.gram y v w),
    dot_deriv (along_d p.cg v) (along_d p.cg w)] at he
  simp only [along_apply p.cf,along_apply p.cg] at he
  exact he.symm

lemma Pair.tangent (p : Pair F G) (x u v w : R n) :
    fderiv ℝ F x w ⬝ᵥ hess F x u v = fderiv ℝ G x w ⬝ᵥ hess G x u v := by
  have ha := p.first x v u w
  have hb := p.first x w u v
  rw [hess_sym p.cf x v u,hess_sym p.cg x v u] at ha
  rw [hess_sym p.cf x w v,hess_sym p.cg x w v,hess_sym p.cf x w u,hess_sym p.cg x w u] at hb
  linarith only [ha,hb,p.first x u v w]

lemma Pair.gauss_hess (p : Pair F G) (x u v a b : R n) :
    hess F x u a ⬝ᵥ hess F x v b - hess G x u a ⬝ᵥ hess G x v b =
    hess F x v a ⬝ᵥ hess F x u b - hess G x v a ⬝ᵥ hess G x u b := by
  have he (y z : R n) : fderiv ℝ F y b ⬝ᵥ fderiv ℝ (fun t => fderiv ℝ F t a) y z =
      fderiv ℝ G y b ⬝ᵥ fderiv ℝ (fun t => fderiv ℝ G t a) y z := by
    rw [along_apply p.cf,along_apply p.cg,p.tangent]
  have h := gauss_diff (along p.cf b) (along_d p.cf a) (along p.cg b) (along_d p.cg a) he x u v
  simpa only [along_apply p.cf,along_apply p.cg] using h

end Jets
variable {F G : Surface n}

lemma normal_part {x : R n} (hf : Function.Injective (fderiv ℝ F x)) (u v : R n) :
    ∃ t, hess F x u v = fderiv ℝ F x t + shape F x u v • normal F x := by
  obtain ⟨t,a,h⟩ := frame_coords hf (hess F x u v)
  have he : shape F x u v = a := by
    unfold shape
    rw [h,dotProduct_add,perp,dotProduct_smul,unit hf,smul_eq_mul,mul_one,zero_add]
  exact ⟨t,by rw [he,h]⟩

lemma Pair.split (p : Pair F G) (x u v : R n) :
    ∃ t, hess F x u v = fderiv ℝ F x t + shape F x u v • normal F x ∧
         hess G x u v = fderiv ℝ G x t + shape G x u v • normal G x := by
  obtain ⟨s,hs⟩ := normal_part (p.fi x) u v
  obtain ⟨t,ht⟩ := normal_part (p.gi x) u v
  have he := p.tangent x u v (s-t)
  rw [hs,ht,dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,
    dotProduct_comm _ (normal F x),dotProduct_comm _ (normal G x),perp,perp,
    smul_zero,smul_zero,add_zero,add_zero,p.gram] at he
  have hh : fderiv ℝ G x (s-t) = 0 := by
    apply dotProduct_self_eq_zero.mp
    have e := sub_eq_zero.mpr he
    rw [← dotProduct_sub, ← map_sub] at e
    exact e
  have hst := sub_eq_zero.mp (p.gi x (hh.trans (map_zero _).symm))
  exact ⟨s,hs,hst.symm ▸ ht⟩

lemma Pair.excess (p : Pair F G) (x a b c d : R n) :
    hess F x a b ⬝ᵥ hess F x c d - hess G x a b ⬝ᵥ hess G x c d =
    shape F x a b * shape F x c d - shape G x a b * shape G x c d := by
  obtain ⟨t,hf,hg⟩ := p.split x a b
  rw [hf,hg,add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,
    p.tangent, add_sub_add_left_eq_sub]
  rfl

lemma Pair.gauss (p : Pair F G) (x u v a b : R n) :
    shape F x u a * shape F x v b - shape G x u a * shape G x v b =
    shape F x v a * shape F x u b - shape G x v a * shape G x u b := by
  rw [← p.excess,← p.excess]
  exact p.gauss_hess x u v a b

end Gromov.EqualMetrics.Normal
end
