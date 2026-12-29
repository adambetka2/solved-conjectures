module

public import Gromov.EqualMetrics.UnitNormal
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Gromov.EqualMetrics.Normal
open Gromov.Targets Filter Topology
open scoped ContDiff Matrix
variable {n q : ℕ}

open Asymptotics

lemma vanish_smul {f : R n → ℝ} {a : R n → R n →L[ℝ] ℝ} {x : R n}
    (hf : DifferentiableAt ℝ f x) (ha : ContinuousAt a x) :
    HasFDerivAt (fun y => (f y - f x) • a y) ((fderiv ℝ f x).smulRight (a x)) x := by
  have hh : HasFDerivAt (fun y => (f y - f x) • (a y - a x)) (0 : R n →L[ℝ] R n →L[ℝ] ℝ) x := by
    have hs := (isBigO_norm_right.mpr hf.hasFDerivAt.isBigO_sub).smul_isLittleO
      ((isLittleO_one_iff ℝ).mpr (show Tendsto (fun y => a y - a x) (𝓝 x) (𝓝 0) by
        simpa using ha.tendsto.sub (tendsto_const_nhds (x := a x))))
    rw [hasFDerivAt_iff_isLittleO]
    simpa only [sub_self,zero_smul,sub_zero,show ∀ z, (0 : R n →L[ℝ] R n →L[ℝ] ℝ) z = 0 from fun z => rfl,smul_eq_mul,
      mul_one,isLittleO_norm_right] using hs
  have he := hh.add ((hf.hasFDerivAt.sub_const (f x)).smul_const (a x))
  simpa only [Pi.add_def,smul_sub,sub_add_cancel,zero_add] using he

section Dot
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma sum_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Fin q → W →L[ℝ] E) (u : W) : (∑ i, M i) u = ∑ i, M i u :=
  map_sum (ContinuousLinearMap.apply ℝ E u) M _

lemma scale_eval (r : ℝ) (M : W →L[ℝ] ℝ) (u : W) : (r • M) u = r * M u := rfl

def part (A B : W → R q) (x : W) : W →L[ℝ] ℝ :=
  ∑ i, B x i • fderiv ℝ (fun y => A y i) x

lemma part_apply {A : W → R q} (hA : Differentiable ℝ A) (B : W → R q) (x u : W) :
    part A B x u = B x ⬝ᵥ fderiv ℝ A x u := by
  have he := fderiv_pi (φ := fun i y => A y i) (differentiableAt_pi.mp (hA x))
  unfold part dotProduct
  simp only [sum_eval,scale_eval]
  exact Finset.sum_congr rfl fun i _ => congrArg (B x i * ·)
    (congrFun (congrArg (fun L : W →L[ℝ] R q => L u) he.symm) i)

lemma dot_diff {A B : W → R q} (hA : Differentiable ℝ A) (hB : Differentiable ℝ B)
    (x : W) : HasFDerivAt (fun y => A y ⬝ᵥ B y) (part B A x + part A B x) x := by
  unfold part dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasFDerivAt.fun_sum fun i _ =>
    ((differentiableAt_pi.mp (hA x) i).hasFDerivAt.mul
      (differentiableAt_pi.mp (hB x) i).hasFDerivAt)

lemma dot_deriv {A B : W → R q} (hA : Differentiable ℝ A) (hB : Differentiable ℝ B)
    (x u : W) : fderiv ℝ (fun y => A y ⬝ᵥ B y) x u =
    A x ⬝ᵥ fderiv ℝ B x u + B x ⬝ᵥ fderiv ℝ A x u := by
  rw [(dot_diff hA hB x).fderiv,← part_apply hB,← part_apply hA]
  rfl

end Dot

def crossTerm (A B : R n → R q) (x : R n) : R n →L[ℝ] R n →L[ℝ] ℝ :=
  ∑ i, (fderiv ℝ (fun y => B y i) x).smulRight (fderiv ℝ (fun y => A y i) x)

lemma cross_apply {A B : R n → R q} (hA : Differentiable ℝ A) (hB : Differentiable ℝ B)
    (x u v : R n) : crossTerm A B x u v = fderiv ℝ B x u ⬝ᵥ fderiv ℝ A x v := by
  have ha := fderiv_pi (φ := fun i y => A y i) (differentiableAt_pi.mp (hA x))
  have hb := fderiv_pi (φ := fun i y => B y i) (differentiableAt_pi.mp (hB x))
  unfold crossTerm dotProduct
  simp only [sum_eval,ContinuousLinearMap.smulRight_apply,
    scale_eval]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg₂ (· * ·)
    (congrFun (congrArg (fun L : R n →L[ℝ] R q => L u) hb.symm) i)
    (congrFun (congrArg (fun L : R n →L[ℝ] R q => L v) ha.symm) i)

lemma part_deriv {A B : R n → R q} (ha : ContDiff ℝ 1 A) (hb : Differentiable ℝ B)
    (x : R n) : HasFDerivAt (part A (fun y => B y - B x)) (crossTerm A B x) x := by
  unfold part crossTerm
  exact HasFDerivAt.fun_sum fun i _ => vanish_smul (differentiableAt_pi.mp (hb x) i)
    ((contDiff_pi.mp ha i).continuous_fderiv one_ne_zero).continuousAt

lemma gauss_diff {A B C D : R n → R q} (ha : ContDiff ℝ 1 A) (hb : Differentiable ℝ B)
    (hc : ContDiff ℝ 1 C) (hd : Differentiable ℝ D)
    (he : ∀ x u, A x ⬝ᵥ fderiv ℝ B x u = C x ⬝ᵥ fderiv ℝ D x u)
    (x u v : R n) :
    fderiv ℝ B x u ⬝ᵥ fderiv ℝ A x v - fderiv ℝ D x u ⬝ᵥ fderiv ℝ C x v =
    fderiv ℝ B x v ⬝ᵥ fderiv ℝ A x u - fderiv ℝ D x v ⬝ᵥ fderiv ℝ C x u := by
  have hA := ha.differentiable one_ne_zero
  have hC := hc.differentiable one_ne_zero
  let f y := A y ⬝ᵥ (B y - B x) - C y ⬝ᵥ (D y - D x)
  have he' (y : R n) : part (fun z => B z - B x) A y = part (fun z => D z - D x) C y := by
    ext z
    rw [part_apply (hb.sub_const _),part_apply (hd.sub_const _),
      (hb y).hasFDerivAt.sub_const (B x) |>.fderiv,(hd y).hasFDerivAt.sub_const (D x) |>.fderiv,he]
  have hf (y : R n) : HasFDerivAt f
      (part A (fun z => B z - B x) y - part C (fun z => D z - D x) y) y := by
    have h := (dot_diff hA (hb.sub_const (B x)) y).sub (dot_diff hC (hd.sub_const (D x)) y)
    rw [he' y, add_sub_add_left_eq_sub] at h
    exact h
  have h := second_derivative_symmetric hf ((part_deriv ha hb x).sub (part_deriv hc hd x)) u v
  rw [← cross_apply hA hb,← cross_apply hC hd,← cross_apply hA hb,← cross_apply hC hd]
  exact h

end Gromov.EqualMetrics.Normal
end
