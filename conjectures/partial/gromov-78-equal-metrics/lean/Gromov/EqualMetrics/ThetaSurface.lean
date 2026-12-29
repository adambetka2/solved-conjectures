module

public import Gromov.EqualMetrics.ThetaOmega

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Real
open Complex Filter Topology Set
open Gromov.EqualMetrics.Theta Gromov.EqualMetrics.ThetaId Gromov.EqualMetrics.ThetaOmega

namespace Gromov.EqualMetrics.ThetaSurface

def wmax : ℝ := 2 * Real.pi * imTau

lemma wmax_pos : 0 < wmax := by dsimp [wmax, imTau]; positivity

lemma hasDerivAt_comp_add_c {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c w : ℂ) :
    HasDerivAt (fun u => f (u + c)) (deriv f (w + c)) w := by
  have hd : DifferentiableAt ℂ (fun u => f (u + c)) w :=
    (hf.comp (differentiable_id.add_const c)) w
  exact hd.hasDerivAt.congr_deriv (deriv_comp_add_const_c hf c w)

lemma hasDerivAt_comp_sub_c {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c w : ℂ) :
    HasDerivAt (fun u => f (u - c)) (deriv f (w - c)) w := by
  simpa [sub_eq_add_neg] using hasDerivAt_comp_add_c hf (-c) w

lemma hasDerivAt_comp_neg_c {f : ℂ → ℂ} (hf : Differentiable ℂ f) (w : ℂ) :
    HasDerivAt (fun u => f (-u)) (-deriv f (-w)) w := by
  have hd : DifferentiableAt ℂ (fun u => f (-u)) w :=
    (hf.comp differentiable_neg) w
  exact hd.hasDerivAt.congr_deriv (deriv_comp_neg_c hf w)

lemma q0_ne_zero : q0 ≠ 0 := by simp [q0, r0_pos.ne']

lemma t1_half_ne (u : ℝ) {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) (a : ℝ) :
    t1 (((u : ℂ) + (w : ℂ) * I + (a : ℂ)) / 2) ≠ 0 := by
  intro h
  obtain ⟨m, n, hmn⟩ := (t1_zero_iff _).mp h
  have him := congrArg Complex.im hmn
  have hp : 0 < Real.pi * imTau := mul_pos Real.pi_pos (by norm_num [imTau])
  have hw_eq : w / 2 = (n : ℝ) * (Real.pi * imTau) := by
    simp only [tau0, div_ofNat_im, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, mul_one, zero_mul, add_zero, zero_add, mul_re, add_re, intCast_re, intCast_im,
      sub_zero, one_div, inv_re, inv_im, re_ofNat, im_ofNat, normSq_ofNat] at him
    linarith
  have hn0 : (0 : ℝ) < (n : ℝ) := by nlinarith [hw0, hw_eq, hp]
  have hn1 : (n : ℝ) < 1 := by dsimp [wmax] at hw1; nlinarith [hw1, hw_eq, hp]
  have : 0 < n ∧ n < 1 := ⟨by exact_mod_cast hn0, by exact_mod_cast hn1⟩
  omega

lemma t2_half_ne (u : ℝ) {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) (a : ℝ) :
    t2 (((u : ℂ) + (w : ℂ) * I + (a : ℂ)) / 2) ≠ 0 := by
  intro h
  have h1 : t1 (((u : ℂ) + (w : ℂ) * I + ((a + Real.pi : ℝ) : ℂ)) / 2) = 0 := by
    rw [show ((u : ℂ) + (w : ℂ) * I + ((a + Real.pi : ℝ) : ℂ)) / 2 =
      ((u : ℂ) + (w : ℂ) * I + (a : ℂ)) / 2 + Real.pi / 2 by push_cast; ring, t1_add_pi_div_two, h]
  exact t1_half_ne u hw0 hw1 (a + Real.pi) h1

lemma t1_iw_ne {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) : t1 ((w : ℂ) * I) ≠ 0 := by
  intro h
  obtain ⟨m, n, hmn⟩ := (t1_zero_iff _).mp h
  have hre := congrArg Complex.re hmn
  have him := congrArg Complex.im hmn
  have hp : 0 < Real.pi * imTau := mul_pos Real.pi_pos (by norm_num [imTau])
  have hw_eq : w = (n : ℝ) * (Real.pi * imTau) := by
    simp [tau0, mul_im, add_im, mul_re, add_re] at him; linarith
  have hre_eq : (m : ℝ) + (n : ℝ) / 2 = 0 := by
    simp [tau0, mul_re, add_re, mul_im, add_im] at hre
    have : ((m : ℝ) + (n : ℝ) / 2) * Real.pi = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right Real.pi_pos.ne'
  have hn0 : (0 : ℝ) < (n : ℝ) := by nlinarith [hw0, hw_eq, hp]
  have hn2 : (n : ℝ) < 2 := by dsimp [wmax] at hw1; nlinarith [hw1, hw_eq, hp]
  have hn1 : n = 1 := by
    have : 0 < n ∧ n < 2 := ⟨by exact_mod_cast hn0, by exact_mod_cast hn2⟩
    omega
  subst hn1
  have : (2 * m + 1 : ℤ) = 0 := by
    exact_mod_cast (by push_cast at hre_eq ⊢; linarith : (2 * (m : ℝ) + 1) = 0)
  omega

lemma t2_om_add_iw_ne {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) :
    t2 ((om : ℂ) + (w : ℂ) * I) ≠ 0 := by
  intro h
  obtain ⟨m, n, hmn⟩ := (t2_zero_iff _).mp h
  have hre := congrArg Complex.re hmn
  have him := congrArg Complex.im hmn
  have hp : 0 < Real.pi * imTau := mul_pos Real.pi_pos (by norm_num [imTau])
  have hw_eq : w = (n : ℝ) * (Real.pi * imTau) := by
    simp [tau0, mul_im, add_im, mul_re, add_re] at him; linarith
  have hn0 : (0 : ℝ) < (n : ℝ) := by nlinarith [hw0, hw_eq, hp]
  have hn2 : (n : ℝ) < 2 := by dsimp [wmax] at hw1; nlinarith [hw1, hw_eq, hp]
  have hn1 : n = 1 := by
    have : 0 < n ∧ n < 2 := ⟨by exact_mod_cast hn0, by exact_mod_cast hn2⟩
    omega
  subst hn1
  have hre_eq : om = ((m + 1 : ℤ) : ℝ) * Real.pi := by
    simp [tau0, mul_re, add_re, mul_im, add_im] at hre; push_cast; linarith
  have hm0 : 0 < om := by linarith [om_gt]
  have hmp : om < Real.pi := by linarith [om_lt, Real.pi_gt_d4]
  have hc0 : (0 : ℝ) < ((m + 1 : ℤ) : ℝ) := by nlinarith [hm0, hre_eq, Real.pi_pos]
  have hc1 : ((m + 1 : ℤ) : ℝ) < 1 := by nlinarith [hmp, hre_eq, Real.pi_pos]
  have : 0 < m + 1 ∧ m + 1 < 1 := ⟨by exact_mod_cast hc0, by exact_mod_cast hc1⟩
  omega

lemma t2_half_iw_ne {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) : t2 ((w : ℂ) * I / 2) ≠ 0 := by
  simpa using t2_half_ne 0 hw0 hw1 0

def gam (u w : ℝ) : ℂ :=
  -I * (R_om : ℂ) * t1 (((u : ℂ) + (w : ℂ) * I - 3 * (om : ℂ)) / 2) /
    t1 (((u : ℂ) + (w : ℂ) * I + (om : ℂ)) / 2)

def gamU (u w : ℝ) : ℂ :=
  -I * (t2 (((u : ℂ) + (w : ℂ) * I - (om : ℂ)) / 2) /
    t1 (((u : ℂ) + (w : ℂ) * I + (om : ℂ)) / 2)) ^ 2

def W1 (w : ℝ) : ℂ :=
  I * deriv t1 0 / (2 * t2 om) * t2 ((om : ℂ) - (w : ℂ) * I) / t1 ((w : ℂ) * I)

def eh (u w : ℝ) : ℝ := ‖gamU u w‖

def esig (u w : ℝ) : ℂ := gamU u w / (eh u w : ℂ)

def cB : ℝ := R_om ^ 2 * (t1R (2 * om) / t1Rd 0)

def Bhat (u w : ℝ) : ℝ :=
  cB * ((t2Rdd om / t2R om) * (w / 2) -
    (deriv t2 (((u : ℂ) + (w : ℂ) * I - (om : ℂ)) / 2) /
      t2 (((u : ℂ) + (w : ℂ) * I - (om : ℂ)) / 2)).im)

def btilde (w : ℝ) : ℂ :=
  2 * t2 om / deriv t1 0 * (t2 ((w : ℂ) * I - om) / t1 ((w : ℂ) * I)) *
    (((t2Rdd om / t2R om) * (w / 2) -
      (deriv t2 ((w : ℂ) * I / 2) / t2 ((w : ℂ) * I / 2)).im : ℝ) : ℂ) -
  I * (t1 ((w : ℂ) * I / 2 - om) / t2 ((w : ℂ) * I / 2)) ^ 2

def sC (z : ℂ) : ℂ := -t1 (z - om) * t1 (z + om) / t2 z ^ 2

def sFn (w : ℝ) : ℝ := (sC ((w : ℂ) * I / 2)).re

lemma eh_pos (u : ℝ) {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) : 0 < eh u w := by
  dsimp [eh, gamU]
  have h1 : t2 (((u : ℂ) + (w : ℂ) * I - (om : ℂ)) / 2) ≠ 0 := by
    simpa [sub_eq_add_neg] using t2_half_ne u hw0 hw1 (-om)
  have h2 : t1 (((u : ℂ) + (w : ℂ) * I + (om : ℂ)) / 2) ≠ 0 := t1_half_ne u hw0 hw1 om
  exact norm_pos_iff.mpr (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (pow_ne_zero 2 (div_ne_zero h1 h2)))

lemma norm_esig (u : ℝ) {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) : ‖esig u w‖ = 1 := by
  dsimp [esig]
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (eh_pos u hw0 hw1).le]
  exact div_self (eh_pos u hw0 hw1).ne'

lemma gam_add_two_pi (u w : ℝ) : gam (u + 2 * Real.pi) w = gam u w := by
  simp only [gam]
  have h1 : (((u + 2 * Real.pi : ℝ) : ℂ) + (w : ℂ) * I - 3 * (om : ℂ)) / 2 =
      (((u : ℂ) + (w : ℂ) * I - 3 * (om : ℂ)) / 2) + Real.pi := by push_cast; ring
  have h2 : (((u + 2 * Real.pi : ℝ) : ℂ) + (w : ℂ) * I + (om : ℂ)) / 2 =
      (((u : ℂ) + (w : ℂ) * I + (om : ℂ)) / 2) + Real.pi := by push_cast; ring
  rw [h1, h2, t1_add_pi, t1_add_pi]; ring

lemma gamU_add_two_pi (u w : ℝ) : gamU (u + 2 * Real.pi) w = gamU u w := by
  simp only [gamU]
  have h1 : (((u + 2 * Real.pi : ℝ) : ℂ) + (w : ℂ) * I - (om : ℂ)) / 2 =
      (((u : ℂ) + (w : ℂ) * I - (om : ℂ)) / 2) + Real.pi := by push_cast; ring
  have h2 : (((u + 2 * Real.pi : ℝ) : ℂ) + (w : ℂ) * I + (om : ℂ)) / 2 =
      (((u : ℂ) + (w : ℂ) * I + (om : ℂ)) / 2) + Real.pi := by push_cast; ring
  rw [h1, h2, t2_add_pi, t1_add_pi, neg_div_neg_eq]

lemma Bhat_add_two_pi (u w : ℝ) : Bhat (u + 2 * Real.pi) w = Bhat u w := by
  simp only [Bhat]
  have h1 : (((u + 2 * Real.pi : ℝ) : ℂ) + (w : ℂ) * I - (om : ℂ)) / 2 =
      (((u : ℂ) + (w : ℂ) * I - (om : ℂ)) / 2) + Real.pi := by push_cast; ring
  rw [h1, t2_deriv_add_pi, t2_add_pi, neg_div_neg_eq]

lemma hasDerivAt_gam_holo (u : ℝ) {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) :
    HasDerivAt (fun ζ : ℂ => -I * (R_om : ℂ) * t1 (ζ - 3 * om / 2) / t1 (ζ + om / 2))
      (2 * gamU u w) (((u : ℂ) + (w : ℂ) * I) / 2) := by
  let z : ℂ := ((u : ℂ) + (w : ℂ) * I) / 2
  have hb : t1 (z + om / 2) ≠ 0 := by
    have : z + om / 2 = ((u : ℂ) + (w : ℂ) * I + (om : ℂ)) / 2 := by dsimp [z]; ring
    rw [this]; exact t1_half_ne u hw0 hw1 om
  have hn : HasDerivAt (fun ζ => -I * (R_om : ℂ) * t1 (ζ - 3 * om / 2))
      (-I * (R_om : ℂ) * deriv t1 (z - 3 * om / 2)) z :=
    (hasDerivAt_comp_sub_c differentiable_t1 (3 * om / 2) z).const_mul _
  have hd : HasDerivAt (fun ζ => t1 (ζ + om / 2)) (deriv t1 (z + om / 2)) z :=
    hasDerivAt_comp_add_c differentiable_t1 (om / 2) z
  refine (hn.div hd hb).congr_deriv ?_
  have hw_eq := wronskian_t1_t2_shift z
  have heq_u : z - om / 2 = ((u : ℂ) + (w : ℂ) * I - (om : ℂ)) / 2 := by dsimp [z]; ring
  have heq_p : z + om / 2 = ((u : ℂ) + (w : ℂ) * I + (om : ℂ)) / 2 := by dsimp [z]; ring
  dsimp [gamU]; rw [← heq_u, ← heq_p]
  have hrhs : 2 * (-I * (t2 (z - om / 2) / t1 (z + om / 2)) ^ 2) =
      -I * (2 * t2 (z - om / 2) ^ 2) / t1 (z + om / 2) ^ 2 := by ring
  rw [hrhs, ← hw_eq]; field_simp [hb]; ring

lemma hasDerivAt_gam_u (u : ℝ) {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) :
    HasDerivAt (fun t : ℝ => gam t w) (gamU u w) u := by
  have hf := hasDerivAt_gam_holo u hw0 hw1
  have hz : HasDerivAt (fun t : ℝ => ((t : ℂ) + (w : ℂ) * I) / 2) (1 / 2 : ℂ) u :=
    (((hasDerivAt_id u).ofReal_comp.add_const ((w : ℂ) * I)).div_const 2).congr_deriv (by simp)
  have hcomp := (hf.comp u hz).congr_deriv (by simp; ring)
  have heq : (fun t : ℝ => -I * (R_om : ℂ) * t1 ((((t : ℂ) + (w : ℂ) * I) / 2) - 3 * om / 2) /
      t1 ((((t : ℂ) + (w : ℂ) * I) / 2) + om / 2)) = fun t : ℝ => gam t w := by
    funext t; dsimp [gam]; congr 2 <;> congr 1 <;> ring
  exact heq ▸ hcomp

lemma hasDerivAt_gam_w (u : ℝ) {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) :
    HasDerivAt (fun t : ℝ => gam u t) (I * gamU u w) w := by
  have hf := hasDerivAt_gam_holo u hw0 hw1
  have hz : HasDerivAt (fun t : ℝ => ((u : ℂ) + (t : ℂ) * I) / 2) (I / 2 : ℂ) w :=
    ((((hasDerivAt_id w).ofReal_comp.mul_const I).const_add (u : ℂ)).div_const 2).congr_deriv (by simp)
  have hcomp0 := (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt w hz
  change HasDerivAt (fun t : ℝ => -I * (R_om : ℂ) * t1 ((((u : ℂ) + (t : ℂ) * I) / 2) - 3 * om / 2) /
      t1 ((((u : ℂ) + (t : ℂ) * I) / 2) + om / 2))
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (2 * gamU u w)) (I / 2)) w at hcomp0
  have hd_eq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (2 * gamU u w)) (I / 2) = I * gamU u w := by
    simp; ring
  have hcomp : HasDerivAt (fun t : ℝ => -I * (R_om : ℂ) * t1 ((((u : ℂ) + (t : ℂ) * I) / 2) - 3 * om / 2) /
      t1 ((((u : ℂ) + (t : ℂ) * I) / 2) + om / 2)) (I * gamU u w) w := hd_eq ▸ hcomp0
  have heq : (fun t : ℝ => -I * (R_om : ℂ) * t1 ((((u : ℂ) + (t : ℂ) * I) / 2) - 3 * om / 2) /
      t1 ((((u : ℂ) + (t : ℂ) * I) / 2) + om / 2)) = fun t : ℝ => gam u t := by
    funext t; dsimp [gam]; congr 2 <;> congr 1 <;> ring
  exact heq ▸ hcomp

lemma two_re_gam_conj_W1 (u : ℝ) {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) :
    2 * (gam u w * starRingEnd ℂ (W1 w)).re = eh u w := by
  let y : ℂ := (w : ℂ) * I / 2
  let z0 : ℂ := ((u : ℂ) + (w : ℂ) * I) / 2
  have h2y_eq : 2 * y = (w : ℂ) * I := by dsimp [y]; ring
  have ht1_2y : t1 (2 * y) ≠ 0 := by rw [h2y_eq]; exact t1_iw_ne hw0 hw1
  have ht2_oy : t2 ((om : ℂ) + 2 * y) ≠ 0 := by rw [h2y_eq]; exact t2_om_add_iw_ne hw0 hw1
  let cW : ℂ := (R_om : ℂ) * deriv t1 0 / (2 * t2 om)
  let A : ℂ → ℂ := fun z =>
    cW * (t1 (z - 3 * om / 2) * t1 (z - 2 * y + om / 2) * t2 (om + 2 * y) -
      t1 (z - 2 * y - 3 * om / 2) * t1 (z + om / 2) * t2 (om - 2 * y))
  let B : ℂ → ℂ := fun z => t1 (2 * y) * t2 (z - om / 2) * t2 (z - 2 * y - om / 2)
  have hA_diff : Differentiable ℂ A := by
    dsimp [A]
    exact (((differentiable_t1.comp (differentiable_id.sub_const _)).mul
      (differentiable_t1.comp (differentiable_id.sub_const _ |>.add_const _)) |>.mul_const _).sub
      ((differentiable_t1.comp (differentiable_id.sub_const _ |>.sub_const _)).mul
      (differentiable_t1.comp (differentiable_id.add_const _)) |>.mul_const _)).const_mul _
  have hB_diff : Differentiable ℂ B := by
    dsimp [B]
    exact ((differentiable_t2.comp (differentiable_id.sub_const _)).const_mul _).mul
      (differentiable_t2.comp (differentiable_id.sub_const _ |>.sub_const _))
  have hdB (z : ℂ) : deriv B z =
      t1 (2 * y) * (deriv t2 (z - om / 2) * t2 (z - 2 * y - om / 2) +
        t2 (z - om / 2) * deriv t2 (z - 2 * y - om / 2)) := by
    have h1 := hasDerivAt_comp_sub_c differentiable_t2 (om / 2) z
    have h2 : HasDerivAt (fun v => t2 (v - 2 * y - om / 2)) (deriv t2 (z - 2 * y - om / 2)) z := by
      have h' := hasDerivAt_comp_add_c differentiable_t2 (-(2 * y) - om / 2) z
      have heq_f : (fun v => t2 (v + (-(2 * y) - om / 2))) = fun v => t2 (v - 2 * y - om / 2) := by
        funext v; congr 1; ring
      have heq_p : z + (-(2 * y) - om / 2) = z - 2 * y - om / 2 := by ring
      rw [heq_f, heq_p] at h'; exact h'
    have hprod := ((h1.mul h2).const_mul (t1 (2 * y))).deriv
    change deriv (fun v => t1 (2 * y) * (t2 (v - om / 2) * t2 (v - 2 * y - om / 2))) z = _ at hprod
    have hB_eq : B = fun v => t1 (2 * y) * (t2 (v - om / 2) * t2 (v - 2 * y - om / 2)) := by
      funext v; dsimp [B]; ring
    rw [hB_eq, hprod]
  have hB_zero (z : ℂ) (hz : B z = 0) : A z = 0 ∧ deriv B z ≠ 0 := by
    have hmul : t2 (z - om / 2) = 0 ∨ t2 (z - 2 * y - om / 2) = 0 := by
      dsimp [B] at hz
      rcases mul_eq_zero.mp hz with h1 | h2
      · exact Or.inl ((mul_eq_zero.mp h1).resolve_left ht1_2y)
      · exact Or.inr h2
    have hA_lat (k l : ℤ) (v : ℂ) :
        A (v + (k : ℂ) * Real.pi + (l : ℂ) * (Real.pi * tau0)) = 0 ↔ A v = 0 := by
      have hAp (v : ℂ) : A (v + Real.pi) = A v := by
        simp only [A,
          show v + Real.pi - 3 * om / 2 = (v - 3 * om / 2) + Real.pi by ring,
          show v + Real.pi - 2 * y + om / 2 = (v - 2 * y + om / 2) + Real.pi by ring,
          show v + Real.pi - 2 * y - 3 * om / 2 = (v - 2 * y - 3 * om / 2) + Real.pi by ring,
          show v + Real.pi + om / 2 = (v + om / 2) + Real.pi by ring,
          t1_add_pi]; ring
      have hAq (v : ℂ) : A (v + Real.pi * tau0) =
          q0⁻¹ ^ 2 * exp (-4 * (v - y - om / 2) * I) * A v := by
        simp only [A,
          show v + Real.pi * tau0 - 3 * om / 2 = (v - 3 * om / 2) + Real.pi * tau0 by ring,
          show v + Real.pi * tau0 - 2 * y + om / 2 = (v - 2 * y + om / 2) + Real.pi * tau0 by ring,
          show v + Real.pi * tau0 - 2 * y - 3 * om / 2 = (v - 2 * y - 3 * om / 2) + Real.pi * tau0 by ring,
          show v + Real.pi * tau0 + om / 2 = (v + om / 2) + Real.pi * tau0 by ring,
          t1_add_pi_tau]
        have he1 : exp (-2 * (v - 3 * om / 2) * I) * exp (-2 * (v - 2 * y + om / 2) * I) =
            exp (-4 * (v - y - om / 2) * I) := by rw [← exp_add]; congr 1; ring
        have he2 : exp (-2 * (v - 2 * y - 3 * om / 2) * I) * exp (-2 * (v + om / 2) * I) =
            exp (-4 * (v - y - om / 2) * I) := by rw [← exp_add]; congr 1; ring
        linear_combination cW * t1 (v - 3 * om / 2) * t1 (v - 2 * y + om / 2) * t2 (om + 2 * y) *
          q0⁻¹ ^ 2 * he1 -
          cW * t1 (v - 2 * y - 3 * om / 2) * t1 (v + om / 2) * t2 (om - 2 * y) * q0⁻¹ ^ 2 * he2
      have hpi (v : ℂ) (r : ℤ) : A (v + (r : ℂ) * Real.pi) = A v := by
        induction r using Int.induction_on with
        | zero => simp
        | succ s ih => rw [show v + (((s : ℤ) + 1 : ℤ) : ℂ) * Real.pi = (v + (((s : ℤ) : ℂ) * Real.pi)) + Real.pi by push_cast; ring, hAp, ih]
        | pred s ih =>
          have h := hAp (v + ((-(s : ℤ) - 1 : ℤ) : ℂ) * Real.pi)
          rw [show v + ((-(s : ℤ) - 1 : ℤ) : ℂ) * Real.pi + Real.pi = v + ((-(s : ℤ) : ℤ) : ℂ) * Real.pi by push_cast; ring] at h
          exact h.symm.trans ih
      have htau (v : ℂ) (r : ℤ) : A (v + (r : ℂ) * (Real.pi * tau0)) = 0 ↔ A v = 0 := by
        induction r using Int.induction_on with
        | zero => simp
        | succ s ih =>
          rw [show v + (((s : ℤ) + 1 : ℤ) : ℂ) * (Real.pi * tau0) = (v + (((s : ℤ) : ℂ) * (Real.pi * tau0))) + Real.pi * tau0 by push_cast; ring, hAq]
          have hne : q0⁻¹ ^ 2 * exp (-4 * (v + (((s : ℤ) : ℂ) * (Real.pi * tau0)) - y - om / 2) * I) ≠ 0 :=
            mul_ne_zero (pow_ne_zero 2 (inv_ne_zero q0_ne_zero)) (exp_ne_zero _)
          exact (mul_eq_zero.trans (or_iff_right hne)).trans ih
        | pred s ih =>
          have h := hAq (v + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0))
          rw [show v + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0) + Real.pi * tau0 = v + ((-(s : ℤ) : ℤ) : ℂ) * (Real.pi * tau0) by push_cast; ring] at h
          have hne : q0⁻¹ ^ 2 * exp (-4 * (v + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0) - y - om / 2) * I) ≠ 0 :=
            mul_ne_zero (pow_ne_zero 2 (inv_ne_zero q0_ne_zero)) (exp_ne_zero _)
          exact (mul_eq_zero.trans (or_iff_right hne)).symm.trans (by rw [← h]; exact ih)
      rw [htau, hpi]
    rcases hmul with h1 | h2
    · obtain ⟨m, n, hmn⟩ := (t2_zero_iff _).mp h1
      have hz_eq : z = Real.pi / 2 + om / 2 + (m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0) := by
        linear_combination hmn
      have hA0 : A (Real.pi / 2 + om / 2) = 0 := by
        simp only [A,
          show (Real.pi : ℂ) / 2 + om / 2 - 3 * om / 2 = -(om : ℂ) + Real.pi / 2 by ring,
          show (Real.pi : ℂ) / 2 + om / 2 - 2 * y + om / 2 = (om - 2 * y) + Real.pi / 2 by ring,
          show (Real.pi : ℂ) / 2 + om / 2 - 2 * y - 3 * om / 2 = -(om + 2 * y) + Real.pi / 2 by ring,
          show (Real.pi : ℂ) / 2 + om / 2 + om / 2 = (om : ℂ) + Real.pi / 2 by ring,
          t1_add_pi_div_two, t2_neg]; ring
      have hd1 : deriv t2 (z - om / 2) ≠ 0 := by
        rw [hmn, show (Real.pi : ℂ) / 2 + (m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0) =
            ((m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0)) + Real.pi / 2 by ring,
          t2_deriv_add_pi_div_two, neg_ne_zero]
        exact t1_deriv_eq_of_zero.mpr deriv_t1_zero_ne
      have ht2_2 : t2 (z - 2 * y - om / 2) ≠ 0 := by
        intro h2'
        obtain ⟨m', n', hmn'⟩ := (t2_zero_iff _).mp h2'
        apply ht1_2y; rw [t1_zero_iff]
        exact ⟨m - m', n - n', by push_cast; linear_combination hmn - hmn'⟩
      refine ⟨by rw [hz_eq]; exact (hA_lat m n _).mpr hA0, ?_⟩
      rw [hdB, h1, zero_mul, add_zero]
      exact mul_ne_zero ht1_2y (mul_ne_zero hd1 ht2_2)
    · obtain ⟨m, n, hmn⟩ := (t2_zero_iff _).mp h2
      have hz_eq : z = Real.pi / 2 + 2 * y + om / 2 + (m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0) := by
        linear_combination hmn
      have hA0 : A (Real.pi / 2 + 2 * y + om / 2) = 0 := by
        simp only [A,
          show (Real.pi : ℂ) / 2 + 2 * y + om / 2 - 3 * om / 2 = -(om - 2 * y) + Real.pi / 2 by ring,
          show (Real.pi : ℂ) / 2 + 2 * y + om / 2 - 2 * y + om / 2 = (om : ℂ) + Real.pi / 2 by ring,
          show (Real.pi : ℂ) / 2 + 2 * y + om / 2 - 2 * y - 3 * om / 2 = -(om : ℂ) + Real.pi / 2 by ring,
          show (Real.pi : ℂ) / 2 + 2 * y + om / 2 + om / 2 = (om + 2 * y) + Real.pi / 2 by ring,
          t1_add_pi_div_two, t2_neg]; ring
      have hd2 : deriv t2 (z - 2 * y - om / 2) ≠ 0 := by
        rw [hmn, show (Real.pi : ℂ) / 2 + (m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0) =
            ((m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0)) + Real.pi / 2 by ring,
          t2_deriv_add_pi_div_two, neg_ne_zero]
        exact t1_deriv_eq_of_zero.mpr deriv_t1_zero_ne
      have ht2_1 : t2 (z - om / 2) ≠ 0 := by
        intro h1'
        obtain ⟨m', n', hmn'⟩ := (t2_zero_iff _).mp h1'
        apply ht1_2y; rw [t1_zero_iff]
        exact ⟨m' - m, n' - n, by push_cast; linear_combination hmn' - hmn⟩
      refine ⟨by rw [hz_eq]; exact (hA_lat m n _).mpr hA0, ?_⟩
      rw [hdB, h2, mul_zero, zero_add]
      exact mul_ne_zero ht1_2y (mul_ne_zero ht2_1 hd2)
  have h1_per (z : ℂ) (_ : B z ≠ 0) : A (z + Real.pi) / B (z + Real.pi) = A z / B z := by
    have hA1 : A (z + Real.pi) = A z := by
      simp only [A,
        show z + Real.pi - 3 * om / 2 = (z - 3 * om / 2) + Real.pi by ring,
        show z + Real.pi - 2 * y + om / 2 = (z - 2 * y + om / 2) + Real.pi by ring,
        show z + Real.pi - 2 * y - 3 * om / 2 = (z - 2 * y - 3 * om / 2) + Real.pi by ring,
        show z + Real.pi + om / 2 = (z + om / 2) + Real.pi by ring, t1_add_pi]; ring
    have hB1 : B (z + Real.pi) = B z := by
      simp only [B,
        show z + Real.pi - om / 2 = (z - om / 2) + Real.pi by ring,
        show z + Real.pi - 2 * y - om / 2 = (z - 2 * y - om / 2) + Real.pi by ring, t2_add_pi]; ring
    rw [hA1, hB1]
  have h2_per (z : ℂ) (_ : B z ≠ 0) :
      A (z + Real.pi * tau0) / B (z + Real.pi * tau0) = A z / B z := by
    have hA2 : A (z + Real.pi * tau0) = q0⁻¹ ^ 2 * exp (-4 * (z - y - om / 2) * I) * A z := by
      simp only [A,
        show z + Real.pi * tau0 - 3 * om / 2 = (z - 3 * om / 2) + Real.pi * tau0 by ring,
        show z + Real.pi * tau0 - 2 * y + om / 2 = (z - 2 * y + om / 2) + Real.pi * tau0 by ring,
        show z + Real.pi * tau0 - 2 * y - 3 * om / 2 = (z - 2 * y - 3 * om / 2) + Real.pi * tau0 by ring,
        show z + Real.pi * tau0 + om / 2 = (z + om / 2) + Real.pi * tau0 by ring, t1_add_pi_tau]
      have he1 : exp (-2 * (z - 3 * om / 2) * I) * exp (-2 * (z - 2 * y + om / 2) * I) =
          exp (-4 * (z - y - om / 2) * I) := by rw [← exp_add]; congr 1; ring
      have he2 : exp (-2 * (z - 2 * y - 3 * om / 2) * I) * exp (-2 * (z + om / 2) * I) =
          exp (-4 * (z - y - om / 2) * I) := by rw [← exp_add]; congr 1; ring
      linear_combination cW * t1 (z - 3 * om / 2) * t1 (z - 2 * y + om / 2) * t2 (om + 2 * y) *
        q0⁻¹ ^ 2 * he1 -
        cW * t1 (z - 2 * y - 3 * om / 2) * t1 (z + om / 2) * t2 (om - 2 * y) * q0⁻¹ ^ 2 * he2
    have hB2 : B (z + Real.pi * tau0) = q0⁻¹ ^ 2 * exp (-4 * (z - y - om / 2) * I) * B z := by
      simp only [B,
        show z + Real.pi * tau0 - om / 2 = (z - om / 2) + Real.pi * tau0 by ring,
        show z + Real.pi * tau0 - 2 * y - om / 2 = (z - 2 * y - om / 2) + Real.pi * tau0 by ring,
        t2_add_pi_tau]
      have he : exp (-2 * (z - om / 2) * I) * exp (-2 * (z - 2 * y - om / 2) * I) =
          exp (-4 * (z - y - om / 2) * I) := by rw [← exp_add]; congr 1; ring
      linear_combination t1 (2 * y) * t2 (z - om / 2) * t2 (z - 2 * y - om / 2) * q0⁻¹ ^ 2 * he
    have hne : q0⁻¹ ^ 2 * exp (-4 * (z - y - om / 2) * I) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (inv_ne_zero q0_ne_zero)) (exp_ne_zero _)
    rw [hA2, hB2, mul_div_mul_left _ _ hne]
  have hB0 : B (-(om : ℂ) / 2) ≠ 0 := by
    simp only [B, show -(om : ℂ) / 2 - om / 2 = -(om : ℂ) by ring,
      show -(om : ℂ) / 2 - 2 * y - om / 2 = -((om : ℂ) + 2 * y) by ring, t2_neg]
    exact mul_ne_zero (mul_ne_zero ht1_2y t2_om_ne) ht2_oy
  have hc0 : A (-(om : ℂ) / 2) / B (-(om : ℂ) / 2) = 1 := by
    apply (div_eq_one_iff_eq hB0).mpr
    simp only [A, B, cW,
      show -(om : ℂ) / 2 - 3 * om / 2 = -(2 * (om : ℂ)) by ring,
      show -(om : ℂ) / 2 - 2 * y + om / 2 = -(2 * y) by ring,
      show -(om : ℂ) / 2 + om / 2 = 0 by ring,
      show -(om : ℂ) / 2 - om / 2 = -(om : ℂ) by ring,
      show -(om : ℂ) / 2 - 2 * y - om / 2 = -((om : ℂ) + 2 * y) by ring,
      t1_zero, t1_neg, t2_neg]
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, deriv_t1_ofReal,
      show (2 * (om : ℂ)) = ((2 * om : ℝ) : ℂ) by push_cast; rfl, t1_ofReal, t2_ofReal]
    have ht1d : (t1Rd 0 : ℂ) ≠ 0 := by exact_mod_cast t1Rd_zero_pos.ne'
    have ht12 : (t1R (2 * om) : ℂ) ≠ 0 := by exact_mod_cast t1R_two_om_pos.ne'
    have ht2o : (t2R om : ℂ) ≠ 0 := by exact_mod_cast t2R_om_pos.ne'
    dsimp [R_om]; push_cast; field_simp [ht1d, ht12, ht2o]; ring
  have hid := eq_of_simple_zeros_div hA_diff hB_diff hB_zero h1_per h2_per hB0 hc0 z0
  rw [one_mul] at hid
  have ht1p : t1 (z0 + om / 2) ≠ 0 := by
    rw [show z0 + om / 2 = ((u : ℂ) + (w : ℂ) * I + (om : ℂ)) / 2 by dsimp [z0]; ring]
    exact t1_half_ne u hw0 hw1 om
  have hcz : starRingEnd ℂ z0 = z0 - 2 * y := by
    dsimp [z0, y]; simp only [map_div₀, map_add, map_mul, conj_ofReal, conj_I, map_ofNat]; ring
  have hcy : starRingEnd ℂ (2 * y) = -(2 * y) := by
    rw [h2y_eq]; simp
  have ht1m : t1 (z0 - 2 * y + om / 2) ≠ 0 := by
    have hconj : starRingEnd ℂ (z0 + om / 2) = z0 - 2 * y + om / 2 := by
      rw [map_add, hcz]; simp [map_div₀, map_ofNat]
    rw [← hconj, ← conj_t1]; exact (map_ne_zero (starRingEnd ℂ)).mpr ht1p
  have hre_c : ((2 * (gam u w * starRingEnd ℂ (W1 w)).re : ℝ) : ℂ) =
      gam u w * starRingEnd ℂ (W1 w) + starRingEnd ℂ (gam u w) * W1 w := by
    have h := add_conj (gam u w * starRingEnd ℂ (W1 w))
    simpa [map_mul] using h.symm
  have hlhs : gam u w * starRingEnd ℂ (W1 w) + starRingEnd ℂ (gam u w) * W1 w =
      A z0 / (t1 (z0 + om / 2) * t1 (z0 - 2 * y + om / 2) * t1 (2 * y)) := by
    have hgam_eq : gam u w = -I * (R_om : ℂ) * t1 (z0 - 3 * om / 2) / t1 (z0 + om / 2) := by
      dsimp [gam, z0]; congr 2 <;> congr 1 <;> ring
    have hW1_eq : W1 w = I * deriv t1 0 / (2 * t2 om) * t2 (om - 2 * y) / t1 (2 * y) := by
      dsimp [W1]; rw [h2y_eq]
    rw [hgam_eq, hW1_eq]
    simp only [map_div₀, map_mul, map_neg, conj_I, conj_ofReal, conj_t1, conj_t2,
      map_sub, map_add, map_ofNat, conj_deriv_t1, map_zero, hcz, hcy]
    rw [show t1 (-(2 * y)) = -t1 (2 * y) from t1_neg _,
      show (om : ℂ) - -(2 * y) = om + 2 * y by ring]
    have hdt1_re : starRingEnd ℂ (deriv t1 0) = deriv t1 0 := by
      rw [conj_deriv_t1, map_zero]
    have hdt1_0 : starRingEnd ℂ (deriv t1 0) = deriv t1 0 := by rw [conj_deriv_t1, map_zero]
    dsimp [A, cW]
    have hterm1 : (-I * (R_om : ℂ) * t1 (z0 - 3 * om / 2) / t1 (z0 + om / 2)) *
        (-I * deriv t1 0 / (2 * t2 om) * t2 (om + 2 * y) / -t1 (2 * y)) =
        ((R_om : ℂ) * deriv t1 0 / (2 * t2 om)) *
          (t1 (z0 - 3 * om / 2) * t1 (z0 - 2 * y + om / 2) * t2 (om + 2 * y)) /
          (t1 (z0 + om / 2) * t1 (z0 - 2 * y + om / 2) * t1 (2 * y)) := by
      field_simp [ht1p, ht1m, ht1_2y, t2_om_ne]
      rw [I_sq]
      have ht1m' : t1 ((2 * (z0 - 2 * y) + om) / 2) ≠ 0 := by convert ht1m using 2; ring
      rw [mul_div_mul_right _ _ ht1m']; ring
    have hterm2 : (I * (R_om : ℂ) * t1 (z0 - 2 * y - 3 * om / 2) / t1 (z0 - 2 * y + om / 2)) *
        (I * deriv t1 0 / (2 * t2 om) * t2 (om - 2 * y) / t1 (2 * y)) =
        -((R_om : ℂ) * deriv t1 0 / (2 * t2 om)) *
          (t1 (z0 - 2 * y - 3 * om / 2) * t1 (z0 + om / 2) * t2 (om - 2 * y)) /
          (t1 (z0 + om / 2) * t1 (z0 - 2 * y + om / 2) * t1 (2 * y)) := by
      field_simp [ht1p, ht1m, ht1_2y, t2_om_ne]
      rw [I_sq]
      have ht1p' : t1 ((z0 * 2 + om) / 2) ≠ 0 := by convert ht1p using 2; ring
      rw [mul_div_mul_right _ _ ht1p']; ring
    rw [neg_neg, hterm1, hterm2]; ring
  have hrhs : ((eh u w : ℝ) : ℂ) =
      B z0 / (t1 (z0 + om / 2) * t1 (z0 - 2 * y + om / 2) * t1 (2 * y)) := by
    have hsq : ((eh u w : ℝ) : ℂ) = ((‖t2 (z0 - om / 2)‖ : ℂ) ^ 2) / ((‖t1 (z0 + om / 2)‖ : ℂ) ^ 2) := by
      have hg : gamU u w = -I * (t2 (z0 - om / 2) / t1 (z0 + om / 2)) ^ 2 := by
        dsimp [gamU, z0]; congr 2 <;> congr 1 <;> ring
      dsimp [eh]; rw [hg, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow, norm_div, div_pow]
      push_cast; rfl
    have hn1 : ((‖t2 (z0 - om / 2)‖ : ℂ) ^ 2) = t2 (z0 - om / 2) * t2 (z0 - 2 * y - om / 2) := by
      have hm := (mul_conj (t2 (z0 - om / 2))).symm
      rw [Complex.normSq_eq_norm_sq] at hm
      rw [show ((‖t2 (z0 - om / 2)‖ : ℂ) ^ 2) = ((‖t2 (z0 - om / 2)‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        ← show t2 (z0 - om / 2) * starRingEnd ℂ (t2 (z0 - om / 2)) = ((‖t2 (z0 - om / 2)‖ ^ 2 : ℝ) : ℂ) from by simpa [Complex.normSq_eq_norm_sq] using hm.symm, conj_t2]
      congr 2; rw [map_sub, hcz]; simp only [map_div₀, conj_ofReal, map_ofNat]
    have hn2 : ((‖t1 (z0 + om / 2)‖ : ℂ) ^ 2) = t1 (z0 + om / 2) * t1 (z0 - 2 * y + om / 2) := by
      have hm := (mul_conj (t1 (z0 + om / 2))).symm
      rw [Complex.normSq_eq_norm_sq] at hm
      rw [show ((‖t1 (z0 + om / 2)‖ : ℂ) ^ 2) = ((‖t1 (z0 + om / 2)‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        ← show t1 (z0 + om / 2) * starRingEnd ℂ (t1 (z0 + om / 2)) = ((‖t1 (z0 + om / 2)‖ ^ 2 : ℝ) : ℂ) from by simpa [Complex.normSq_eq_norm_sq] using hm.symm, conj_t1]
      congr 2; rw [map_add, hcz]; simp only [map_div₀, conj_ofReal, map_ofNat]
    rw [hsq, hn1, hn2]
    dsimp [B]
    field_simp [ht1p, ht1m, ht1_2y]
  have heq_c : ((2 * (gam u w * starRingEnd ℂ (W1 w)).re : ℝ) : ℂ) = ((eh u w : ℝ) : ℂ) := by
    rw [hre_c, hlhs, hrhs, hid]
  exact_mod_cast heq_c

lemma gam_inv_sym (u w : ℝ) :
    gam (2 * om - u) w = (R_om : ℂ) ^ 2 / starRingEnd ℂ (gam u w) := by
  simp only [gam, map_div₀, map_mul, map_neg, conj_I, conj_ofReal, conj_t1, map_sub, map_add,
    map_ofNat]
  have h1 : (((2 * om - u : ℝ) : ℂ) + (w : ℂ) * I - 3 * (om : ℂ)) / 2 =
      -(((u : ℂ) - (w : ℂ) * I + (om : ℂ)) / 2) := by push_cast; ring
  have h2 : (((2 * om - u : ℝ) : ℂ) + (w : ℂ) * I + (om : ℂ)) / 2 =
      -(((u : ℂ) - (w : ℂ) * I - 3 * (om : ℂ)) / 2) := by push_cast; ring
  have h3 : ((u : ℂ) + -(w : ℂ) * I - 3 * (om : ℂ)) / 2 =
      ((u : ℂ) - (w : ℂ) * I - 3 * (om : ℂ)) / 2 := by ring
  have h4 : ((u : ℂ) + -(w : ℂ) * I + (om : ℂ)) / 2 =
      ((u : ℂ) - (w : ℂ) * I + (om : ℂ)) / 2 := by ring
  rw [h1, h2, t1_neg, t1_neg]; simp only [sub_eq_add_neg, neg_mul]
  have hR : (R_om : ℂ) ≠ 0 := by exact_mod_cast R_om_pos.ne'
  rw [show (u : ℂ) + -((w : ℂ) * I) + -(3 * (om : ℂ)) = (u : ℂ) - (w : ℂ) * I - 3 * (om : ℂ) by ring,
    show (u : ℂ) + -((w : ℂ) * I) + (om : ℂ) = (u : ℂ) - (w : ℂ) * I + (om : ℂ) by ring]
  by_cases ha : t1 (((u : ℂ) - (w : ℂ) * I - 3 * (om : ℂ)) / 2) = 0
  · have ha' : t1 (((u : ℂ) + -((w : ℂ) * I) + -(3 * (om : ℂ))) / 2) = 0 := by
      convert ha using 2
    simp [ha, ha']
  · by_cases hb : t1 (((u : ℂ) - (w : ℂ) * I + (om : ℂ)) / 2) = 0
    · have hb' : t1 (((u : ℂ) + -((w : ℂ) * I) + (om : ℂ)) / 2) = 0 := by
        convert hb using 2
      simp [hb, hb']
    · field_simp [hR, ha, hb, I_ne_zero]; rw [I_sq]; ring

lemma gamU_dual_sym (u : ℝ) {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) :
    gamU (Real.pi - u) w = gamU u w / ((‖gamU u w‖ : ℂ) ^ 2) := by
  have hg : gamU u w ≠ 0 := norm_pos_iff.mp (eh_pos u hw0 hw1)
  have hnorm : ((‖gamU u w‖ : ℂ) ^ 2) = gamU u w * starRingEnd ℂ (gamU u w) := by
    rw [mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [hnorm, div_mul_eq_div_div, div_self hg, one_div]
  simp only [gamU, map_mul, map_neg, conj_I, map_pow, map_div₀, conj_t2, conj_t1, map_sub,
    map_add, map_ofNat, conj_ofReal]
  have h1 : (((Real.pi - u : ℝ) : ℂ) + (w : ℂ) * I - (om : ℂ)) / 2 =
      -(((u : ℂ) - (w : ℂ) * I + (om : ℂ)) / 2) + Real.pi / 2 := by push_cast; ring
  have h2 : (((Real.pi - u : ℝ) : ℂ) + (w : ℂ) * I + (om : ℂ)) / 2 =
      -(((u : ℂ) - (w : ℂ) * I - (om : ℂ)) / 2) + Real.pi / 2 := by push_cast; ring
  have h3 : ((u : ℂ) + -(w : ℂ) * I - (om : ℂ)) / 2 = ((u : ℂ) - (w : ℂ) * I - (om : ℂ)) / 2 := by ring
  have h4 : ((u : ℂ) + -(w : ℂ) * I + (om : ℂ)) / 2 = ((u : ℂ) - (w : ℂ) * I + (om : ℂ)) / 2 := by ring
  rw [h1, h2, t2_add_pi_div_two, t1_add_pi_div_two, t1_neg, t2_neg]; simp only [sub_eq_add_neg, neg_mul]
  have ha : t1 (((u : ℂ) - (w : ℂ) * I + (om : ℂ)) / 2) ≠ 0 := by
    intro h
    have hc := congrArg (starRingEnd ℂ) h
    simp only [conj_t1, map_zero, map_div₀, map_add, map_sub, map_mul, conj_I, conj_ofReal,
      map_ofNat] at hc
    exact t1_half_ne u hw0 hw1 om (by simpa [sub_eq_add_neg] using hc)
  have hb : t2 (((u : ℂ) - (w : ℂ) * I - (om : ℂ)) / 2) ≠ 0 := by
    intro h
    have hc := congrArg (starRingEnd ℂ) h
    simp only [conj_t2, map_zero, map_div₀, map_sub, map_mul, conj_I, conj_ofReal,
      map_ofNat] at hc
    exact t2_half_ne u hw0 hw1 (-om) (by simpa [sub_eq_add_neg] using hc)
  field_simp [ha, hb, I_ne_zero]; rw [I_sq]; ring

lemma bhat_holo_eq (z : ℂ) :
    2 * (R_om : ℂ) * t1 (z + om / 2) * t1 (z - 3 * om / 2) =
      (cB : ℂ) * ((t2Rdd om / t2R om : ℂ) * t2 (z - om / 2) ^ 2 -
        (deriv (deriv t2) (z - om / 2) * t2 (z - om / 2) - deriv t2 (z - om / 2) ^ 2)) := by
  let A : ℂ → ℂ := fun w =>
    2 * (R_om : ℂ) * t1 (w + om / 2) * t1 (w - 3 * om / 2) -
      (cB : ℂ) * ((t2Rdd om / t2R om : ℂ) * t2 (w - om / 2) ^ 2 -
        (deriv (deriv t2) (w - om / 2) * t2 (w - om / 2) - deriv t2 (w - om / 2) ^ 2))
  let B : ℂ → ℂ := fun w => t2 (w - om / 2) ^ 2
  have hdt2 := differentiable_deriv_c differentiable_t2
  have hd2t2 := differentiable_deriv_c hdt2
  have hA_diff : Differentiable ℂ A := by
    dsimp [A]
    have ht1a : Differentiable ℂ (fun w : ℂ => t1 (w + om / 2)) := differentiable_t1.comp (differentiable_id.add_const _)
    have ht1b : Differentiable ℂ (fun w : ℂ => t1 (w - 3 * om / 2)) := differentiable_t1.comp (differentiable_id.sub_const _)
    have ht2s : Differentiable ℂ (fun w : ℂ => t2 (w - om / 2)) := differentiable_t2.comp (differentiable_id.sub_const _)
    have hdt2s : Differentiable ℂ (fun w : ℂ => deriv t2 (w - om / 2)) := hdt2.comp (differentiable_id.sub_const _)
    have hd2t2s : Differentiable ℂ (fun w : ℂ => deriv (deriv t2) (w - om / 2)) := hd2t2.comp (differentiable_id.sub_const _)
    exact ((ht1a.const_mul _).mul ht1b).sub ((((ht2s.pow 2).const_mul _).sub ((hd2t2s.mul ht2s).sub (hdt2s.pow 2))).const_mul _)
  have hB_diff : Differentiable ℂ B := (differentiable_t2.comp (differentiable_id.sub_const _)).pow 2
  have hcB_id : (cB : ℂ) * deriv t1 0 ^ 2 = 2 * (R_om : ℂ) * t2 om ^ 2 := by
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, deriv_t1_ofReal, t2_ofReal]
    have ht1d : (t1Rd 0 : ℂ) ≠ 0 := by exact_mod_cast t1Rd_zero_pos.ne'
    have ht12 : (t1R (2 * om) : ℂ) ≠ 0 := by exact_mod_cast t1R_two_om_pos.ne'
    dsimp [cB, R_om]; push_cast; field_simp [ht1d, ht12]
  have hdt2_pi (u : ℂ) : deriv (deriv t2) (u + Real.pi) = -deriv (deriv t2) u := by
    rw [← deriv_comp_add_const_c hdt2 Real.pi u,
      show (fun v => deriv t2 (v + Real.pi)) = -deriv t2 from funext t2_deriv_add_pi]
    exact (hdt2 u).hasDerivAt.neg.deriv
  have hdt2_q (u : ℂ) :
      deriv (deriv t2) (u + Real.pi * tau0) =
        q0⁻¹ * exp (-2 * u * I) * (deriv (deriv t2) u - 4 * I * deriv t2 u - 4 * t2 u) := by
    rw [← deriv_comp_add_const_c hdt2 (Real.pi * tau0) u,
      show (fun v => deriv t2 (v + Real.pi * tau0)) =
        fun v => q0⁻¹ * exp (-2 * v * I) * (deriv t2 v - 2 * I * t2 v) from funext t2_deriv_add_pi_tau]
    have he : HasDerivAt (fun v : ℂ => q0⁻¹ * exp (-2 * v * I))
        ((-2 * I) * q0⁻¹ * exp (-2 * u * I)) u := by
      have ha : HasDerivAt (fun v : ℂ => -2 * v * I) (-2 * I) u := by
        simpa [mul_assoc] using ((hasDerivAt_id u).const_mul (-2 : ℂ)).mul_const I
      exact ((Complex.hasDerivAt_exp _ |>.comp u ha).const_mul q0⁻¹).congr_deriv (by ring)
    have hf : HasDerivAt (fun v => deriv t2 v - 2 * I * t2 v)
        (deriv (deriv t2) u - 2 * I * deriv t2 u) u :=
      (hdt2 u).hasDerivAt.sub ((differentiable_t2 u).hasDerivAt.const_mul (2 * I))
    have hprod := (he.mul hf).deriv
    change deriv (fun v => q0⁻¹ * exp (-2 * v * I) * (deriv t2 v - 2 * I * t2 v)) u = _ at hprod
    rw [hprod]; ring_nf; rw [I_sq]; ring
  have hper1_A (w : ℂ) : A (w + Real.pi) = A w := by
    simp only [A,
      show w + Real.pi + om / 2 = (w + om / 2) + Real.pi by ring,
      show w + Real.pi - 3 * om / 2 = (w - 3 * om / 2) + Real.pi by ring,
      show w + Real.pi - om / 2 = (w - om / 2) + Real.pi by ring,
      t1_add_pi, t2_add_pi, t2_deriv_add_pi, hdt2_pi]; ring
  have hper1_B (w : ℂ) : B (w + Real.pi) = B w := by
    simp only [B, show w + Real.pi - om / 2 = (w - om / 2) + Real.pi by ring, t2_add_pi]; ring
  have hper2_A (w : ℂ) : A (w + Real.pi * tau0) = q0⁻¹ ^ 2 * exp (-4 * (w - om / 2) * I) * A w := by
    have hblk (u : ℂ) :
        deriv (deriv t2) (u + Real.pi * tau0) * t2 (u + Real.pi * tau0) -
          deriv t2 (u + Real.pi * tau0) ^ 2 =
        q0⁻¹ ^ 2 * exp (-4 * u * I) * (deriv (deriv t2) u * t2 u - deriv t2 u ^ 2) := by
      rw [hdt2_q, t2_add_pi_tau, t2_deriv_add_pi_tau]
      have he : exp (-2 * u * I) * exp (-2 * u * I) = exp (-4 * u * I) := by
        rw [← exp_add]; congr 1; ring
      have he2 : exp (-2 * u * I) ^ 2 = exp (-4 * u * I) := by rw [sq, he]
      calc q0⁻¹ * exp (-2 * u * I) * (deriv (deriv t2) u - 4 * I * deriv t2 u - 4 * t2 u) *
              (q0⁻¹ * exp (-2 * u * I) * t2 u) -
            (q0⁻¹ * exp (-2 * u * I) * (deriv t2 u - 2 * I * t2 u)) ^ 2
          = q0⁻¹ ^ 2 * (exp (-2 * u * I) ^ 2) *
              ((deriv (deriv t2) u - 4 * I * deriv t2 u - 4 * t2 u) * t2 u -
                (deriv t2 u - 2 * I * t2 u) ^ 2) := by ring
        _ = q0⁻¹ ^ 2 * exp (-4 * u * I) * (deriv (deriv t2) u * t2 u - deriv t2 u ^ 2) := by
            rw [he2]; congr 1; ring_nf; rw [I_sq]; ring
    have ht1p : t1 (w + Real.pi * tau0 + om / 2) * t1 (w + Real.pi * tau0 - 3 * om / 2) =
        q0⁻¹ ^ 2 * exp (-4 * (w - om / 2) * I) * (t1 (w + om / 2) * t1 (w - 3 * om / 2)) := by
      rw [show w + Real.pi * tau0 + om / 2 = (w + om / 2) + Real.pi * tau0 by ring,
        show w + Real.pi * tau0 - 3 * om / 2 = (w - 3 * om / 2) + Real.pi * tau0 by ring,
        t1_add_pi_tau, t1_add_pi_tau]
      have he : exp (-2 * (w + om / 2) * I) * exp (-2 * (w - 3 * om / 2) * I) =
          exp (-4 * (w - om / 2) * I) := by rw [← exp_add]; congr 1; ring
      linear_combination t1 (w + om / 2) * t1 (w - 3 * om / 2) * q0⁻¹ ^ 2 * he
    have ht2sq : t2 (w + Real.pi * tau0 - om / 2) ^ 2 =
        q0⁻¹ ^ 2 * exp (-4 * (w - om / 2) * I) * t2 (w - om / 2) ^ 2 := by
      rw [show w + Real.pi * tau0 - om / 2 = (w - om / 2) + Real.pi * tau0 by ring, t2_add_pi_tau]
      have he : exp (-2 * (w - om / 2) * I) ^ 2 = exp (-4 * (w - om / 2) * I) := by
        rw [sq, ← exp_add]; congr 1; ring
      calc (q0⁻¹ * exp (-2 * (w - om / 2) * I) * t2 (w - om / 2)) ^ 2
          = q0⁻¹ ^ 2 * exp (-2 * (w - om / 2) * I) ^ 2 * t2 (w - om / 2) ^ 2 := by ring
        _ = q0⁻¹ ^ 2 * exp (-4 * (w - om / 2) * I) * t2 (w - om / 2) ^ 2 := by rw [he]
    dsimp only [A]
    rw [mul_assoc (2 * (R_om : ℂ)), ht1p,
      show w + Real.pi * tau0 - om / 2 = (w - om / 2) + Real.pi * tau0 by ring,
      hblk (w - om / 2),
      show (w - om / 2) + Real.pi * tau0 = w + Real.pi * tau0 - om / 2 by ring,
      ht2sq]
    ring
  have hper2_B (w : ℂ) : B (w + Real.pi * tau0) = q0⁻¹ ^ 2 * exp (-4 * (w - om / 2) * I) * B w := by
    simp only [B, show w + Real.pi * tau0 - om / 2 = (w - om / 2) + Real.pi * tau0 by ring, t2_add_pi_tau]
    have he : exp (-2 * (w - om / 2) * I) ^ 2 = exp (-4 * (w - om / 2) * I) := by
      rw [sq, ← exp_add]; congr 1; ring
    calc (q0⁻¹ * exp (-2 * (w - om / 2) * I) * t2 (w - om / 2)) ^ 2
        = q0⁻¹ ^ 2 * exp (-2 * (w - om / 2) * I) ^ 2 * t2 (w - om / 2) ^ 2 := by ring
      _ = q0⁻¹ ^ 2 * exp (-4 * (w - om / 2) * I) * t2 (w - om / 2) ^ 2 := by rw [he]
  have hdB (w : ℂ) : deriv B w = 2 * t2 (w - om / 2) * deriv t2 (w - om / 2) :=
    (((hasDerivAt_comp_sub_c differentiable_t2 (om / 2) w).pow 2).congr_deriv (by ring)).deriv
  have hd2B (w : ℂ) : deriv (deriv B) w =
      2 * deriv t2 (w - om / 2) ^ 2 + 2 * t2 (w - om / 2) * deriv (deriv t2) (w - om / 2) := by
    rw [show deriv B = fun u => 2 * t2 (u - om / 2) * deriv t2 (u - om / 2) from funext hdB]
    have h1 := (hasDerivAt_comp_sub_c differentiable_t2 (om / 2) w).const_mul 2
    have h2 := hasDerivAt_comp_sub_c hdt2 (om / 2) w
    exact ((h1.mul h2).congr_deriv (by ring)).deriv
  have hA_lat (k l : ℤ) (v : ℂ) :
      A (v + (k : ℂ) * Real.pi + (l : ℂ) * (Real.pi * tau0)) = 0 ↔ A v = 0 := by
    have hpi (u : ℂ) (r : ℤ) : A (u + (r : ℂ) * Real.pi) = A u := by
      induction r using Int.induction_on with
      | zero => simp
      | succ s ih => rw [show u + (((s : ℤ) + 1 : ℤ) : ℂ) * Real.pi = (u + (((s : ℤ) : ℂ) * Real.pi)) + Real.pi by push_cast; ring, hper1_A, ih]
      | pred s ih =>
        have h := hper1_A (u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * Real.pi)
        rw [show u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * Real.pi + Real.pi = u + ((-(s : ℤ) : ℤ) : ℂ) * Real.pi by push_cast; ring] at h
        exact h.symm.trans ih
    have htau (u : ℂ) (r : ℤ) : A (u + (r : ℂ) * (Real.pi * tau0)) = 0 ↔ A u = 0 := by
      induction r using Int.induction_on with
      | zero => simp
      | succ s ih =>
        rw [show u + (((s : ℤ) + 1 : ℤ) : ℂ) * (Real.pi * tau0) = (u + (((s : ℤ) : ℂ) * (Real.pi * tau0))) + Real.pi * tau0 by push_cast; ring, hper2_A]
        have hne : q0⁻¹ ^ 2 * exp (-4 * (u + (((s : ℤ) : ℂ) * (Real.pi * tau0)) - om / 2) * I) ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 (inv_ne_zero q0_ne_zero)) (exp_ne_zero _)
        exact (mul_eq_zero.trans (or_iff_right hne)).trans ih
      | pred s ih =>
        have h := hper2_A (u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0))
        rw [show u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0) + Real.pi * tau0 = u + ((-(s : ℤ) : ℤ) : ℂ) * (Real.pi * tau0) by push_cast; ring] at h
        have hne : q0⁻¹ ^ 2 * exp (-4 * (u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0) - om / 2) * I) ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 (inv_ne_zero q0_ne_zero)) (exp_ne_zero _)
        exact (mul_eq_zero.trans (or_iff_right hne)).symm.trans (by rw [← h]; exact ih)
    rw [htau, hpi]
  have hA0 : A (Real.pi / 2 + om / 2) = 0 := by
    simp only [A,
      show (Real.pi : ℂ) / 2 + om / 2 + om / 2 = (om : ℂ) + Real.pi / 2 by ring,
      show (Real.pi : ℂ) / 2 + om / 2 - 3 * om / 2 = -(om : ℂ) + Real.pi / 2 by ring,
      show (Real.pi : ℂ) / 2 + om / 2 - om / 2 = (0 : ℂ) + Real.pi / 2 by ring,
      t1_add_pi_div_two, t2_add_pi_div_two, t2_deriv_add_pi_div_two, t2_neg, t1_zero]
    linear_combination -hcB_id
  have hdA0 : deriv A (Real.pi / 2 + om / 2) = 0 := by
    have hev (ζ : ℂ) : A (Real.pi / 2 + om / 2 + ζ) = A (Real.pi / 2 + om / 2 - ζ) := by
      simp only [A,
        show (Real.pi : ℂ) / 2 + om / 2 + ζ + om / 2 = (om + ζ) + Real.pi / 2 by ring,
        show (Real.pi : ℂ) / 2 + om / 2 + ζ - 3 * om / 2 = (-om + ζ) + Real.pi / 2 by ring,
        show (Real.pi : ℂ) / 2 + om / 2 + ζ - om / 2 = ζ + Real.pi / 2 by ring,
        show (Real.pi : ℂ) / 2 + om / 2 - ζ + om / 2 = (om - ζ) + Real.pi / 2 by ring,
        show (Real.pi : ℂ) / 2 + om / 2 - ζ - 3 * om / 2 = (-om - ζ) + Real.pi / 2 by ring,
        show (Real.pi : ℂ) / 2 + om / 2 - ζ - om / 2 = (-ζ) + Real.pi / 2 by ring,
        t1_add_pi_div_two, t2_add_pi_div_two, t2_deriv_add_pi_div_two, t2_deriv2_add_pi_div_two,
        t1_neg, t1_deriv_neg, t1_deriv2_neg,
        show -(om : ℂ) + ζ = -(om - ζ) by ring,
        show -(om : ℂ) - ζ = -(om + ζ) by ring,
        t2_neg]; ring
    have hd1 : HasDerivAt (fun ζ => A (Real.pi / 2 + om / 2 + ζ)) (deriv A (Real.pi / 2 + om / 2)) 0 := by
      simpa [add_comm] using hasDerivAt_comp_add_c hA_diff (Real.pi / 2 + om / 2) 0
    have hd2 : HasDerivAt (fun ζ => A (Real.pi / 2 + om / 2 - ζ)) (-deriv A (Real.pi / 2 + om / 2)) 0 := by
      have h : HasDerivAt (fun ζ => A (-ζ + (Real.pi / 2 + om / 2))) (-deriv A (Real.pi / 2 + om / 2)) 0 := by
        have hg : Differentiable ℂ (fun u => A (u + (Real.pi / 2 + om / 2))) :=
          hA_diff.comp (differentiable_id.add_const _)
        have := hasDerivAt_comp_neg_c hg 0
        rw [deriv_comp_add_const_c hA_diff _ (-0)] at this; simpa using this
      simpa [sub_eq_add_neg, add_comm] using h
    rw [show (fun ζ => A (Real.pi / 2 + om / 2 + ζ)) = fun ζ => A (Real.pi / 2 + om / 2 - ζ) from funext hev] at hd1
    have huniq := hd1.unique hd2
    linear_combination huniq / 2
  have hB_zero (w : ℂ) (hw : B w = 0) :
      A w = 0 ∧ deriv A w = 0 ∧ deriv B w = 0 ∧ deriv (deriv B) w ≠ 0 := by
    have ht2z : t2 (w - om / 2) = 0 := eq_zero_of_pow_eq_zero hw
    obtain ⟨m, n, hmn⟩ := (t2_zero_iff _).mp ht2z
    have hw_eq : w = Real.pi / 2 + om / 2 + (m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0) := by
      linear_combination hmn
    have hdAz : deriv A w = 0 := by
      have hAp_d (u : ℂ) : deriv A (u + Real.pi) = deriv A u := by
        rw [← deriv_comp_add_const_c hA_diff Real.pi u]
        exact congrArg (fun f => deriv f u) (funext hper1_A)
      have hAq_d (u : ℂ) (hau : A u = 0) :
          deriv A (u + Real.pi * tau0) = q0⁻¹ ^ 2 * exp (-4 * (u - om / 2) * I) * deriv A u := by
        rw [← deriv_comp_add_const_c hA_diff (Real.pi * tau0) u,
          show (fun y => A (y + Real.pi * tau0)) =
            fun y => q0⁻¹ ^ 2 * exp (-4 * (y - om / 2) * I) * A y from funext hper2_A]
        have he : HasDerivAt (fun y : ℂ => q0⁻¹ ^ 2 * exp (-4 * (y - om / 2) * I))
            ((-4 * I) * q0⁻¹ ^ 2 * exp (-4 * (u - om / 2) * I)) u := by
          have ha : HasDerivAt (fun y : ℂ => -4 * (y - om / 2) * I) (-4 * I) u := by
            simpa [mul_assoc] using (((hasDerivAt_id u).sub_const _).const_mul (-4 : ℂ)).mul_const I
          exact ((Complex.hasDerivAt_exp _ |>.comp u ha).const_mul (q0⁻¹ ^ 2)).congr_deriv (by ring)
        have hprod := (he.mul (hA_diff u).hasDerivAt).deriv
        change deriv (fun y => q0⁻¹ ^ 2 * exp (-4 * (y - om / 2) * I) * A y) u = _ at hprod
        rw [hprod, hau]; ring
      have hpi_d (u : ℂ) (r : ℤ) : deriv A (u + (r : ℂ) * Real.pi) = deriv A u := by
        induction r using Int.induction_on with
        | zero => simp
        | succ s ih => rw [show u + (((s : ℤ) + 1 : ℤ) : ℂ) * Real.pi = (u + (((s : ℤ) : ℂ) * Real.pi)) + Real.pi by push_cast; ring, hAp_d, ih]
        | pred s ih =>
          have h := hAp_d (u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * Real.pi)
          rw [show u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * Real.pi + Real.pi = u + ((-(s : ℤ) : ℤ) : ℂ) * Real.pi by push_cast; ring] at h
          exact h.symm.trans ih
      have htau_d (u : ℂ) (hu : A u = 0) (r : ℤ) :
          A (u + (r : ℂ) * (Real.pi * tau0)) = 0 ∧ (deriv A (u + (r : ℂ) * (Real.pi * tau0)) = 0 ↔ deriv A u = 0) := by
        induction r using Int.induction_on with
        | zero => simp [hu]
        | succ s ih =>
          have hA_sh : A (u + (((s : ℤ) + 1 : ℤ) : ℂ) * (Real.pi * tau0)) = 0 := by
            rw [show u + (((s : ℤ) + 1 : ℤ) : ℂ) * (Real.pi * tau0) = (u + (((s : ℤ) : ℂ) * (Real.pi * tau0))) + Real.pi * tau0 by push_cast; ring]
            simpa using (hA_lat 0 1 _).mpr ih.1
          refine ⟨hA_sh, ?_⟩
          rw [show u + (((s : ℤ) + 1 : ℤ) : ℂ) * (Real.pi * tau0) = (u + (((s : ℤ) : ℂ) * (Real.pi * tau0))) + Real.pi * tau0 by push_cast; ring,
            hAq_d _ ih.1]
          have hne : q0⁻¹ ^ 2 * exp (-4 * (u + (((s : ℤ) : ℂ) * (Real.pi * tau0)) - om / 2) * I) ≠ 0 :=
            mul_ne_zero (pow_ne_zero 2 (inv_ne_zero q0_ne_zero)) (exp_ne_zero _)
          exact (mul_eq_zero.trans (or_iff_right hne)).trans ih.2
        | pred s ih =>
          have hA_sh : A (u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0)) = 0 := by
            apply (hA_lat 0 1 _).mp
            rw [show u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0) + ((0 : ℤ) : ℂ) * (Real.pi : ℂ) + ((1 : ℤ) : ℂ) * (Real.pi * tau0) =
              u + ((-(s : ℤ) : ℤ) : ℂ) * (Real.pi * tau0) by push_cast; ring]
            exact ih.1
          refine ⟨hA_sh, ?_⟩
          have hd_sh := hAq_d (u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0)) hA_sh
          rw [show u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0) + Real.pi * tau0 = u + ((-(s : ℤ) : ℤ) : ℂ) * (Real.pi * tau0) by push_cast; ring] at hd_sh
          have hne : q0⁻¹ ^ 2 * exp (-4 * (u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0) - om / 2) * I) ≠ 0 :=
            mul_ne_zero (pow_ne_zero 2 (inv_ne_zero q0_ne_zero)) (exp_ne_zero _)
          rw [← ih.2, hd_sh]; exact (mul_eq_zero.trans (or_iff_right hne)).symm
      rw [hw_eq]
      have hAm : A (Real.pi / 2 + om / 2 + (m : ℂ) * Real.pi) = 0 := by
        simpa using (hA_lat m 0 _).mpr hA0
      exact (htau_d _ hAm n).2.mpr (by rw [hpi_d]; exact hdA0)
    have hdbz : deriv B w = 0 := by rw [hdB, ht2z, mul_zero, zero_mul]
    have hd2bz : deriv (deriv B) w ≠ 0 := by
      rw [hd2B, ht2z, mul_zero, zero_mul, add_zero]
      have ht2d_ne : deriv t2 (w - om / 2) ≠ 0 := by
        rw [hmn, show (Real.pi : ℂ) / 2 + (m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0) =
            ((m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0)) + Real.pi / 2 by ring,
          t2_deriv_add_pi_div_two, neg_ne_zero]
        exact t1_deriv_eq_of_zero.mpr deriv_t1_zero_ne
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 ht2d_ne)
    exact ⟨by rw [hw_eq]; exact (hA_lat m n _).mpr hA0, hdAz, hdbz, hd2bz⟩
  have hB0 : B (-(om : ℂ) / 2) ≠ 0 := by
    dsimp [B]; rw [show -(om : ℂ) / 2 - om / 2 = -(om : ℂ) by ring, t2_neg]
    exact pow_ne_zero 2 t2_om_ne
  have hc0 : A (-(om : ℂ) / 2) / B (-(om : ℂ) / 2) = 0 := by
    have hA_val : A (-(om : ℂ) / 2) = 0 := by
      simp only [A,
        show -(om : ℂ) / 2 + om / 2 = 0 by ring,
        show -(om : ℂ) / 2 - om / 2 = -(om : ℂ) by ring,
        t1_zero, t2_neg, t2_deriv_neg, t2_deriv2_neg, deriv_t2_om, t2_ofReal, deriv2_t2_ofReal]
      have ht2r : (t2R om : ℂ) ≠ 0 := by exact_mod_cast t2R_om_pos.ne'
      field_simp [ht2r]; ring
    simp [hA_val]
  have hz_eq := eq_of_double_zeros_div hA_diff hB_diff hB_zero
    (fun w _ => by rw [hper1_A, hper1_B])
    (fun w _ => by
      have hne : q0⁻¹ ^ 2 * exp (-4 * (w - om / 2) * I) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 (inv_ne_zero q0_ne_zero)) (exp_ne_zero _)
      rw [hper2_A, hper2_B, mul_div_mul_left _ _ hne])
    hB0 hc0 z
  rw [zero_mul] at hz_eq
  exact sub_eq_zero.mp hz_eq

lemma hasDerivAt_bhat_holo (u : ℝ) {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) :
    HasDerivAt (fun ζ : ℂ => (cB : ℂ) * ((t2Rdd om / t2R om : ℂ) * ζ -
      deriv t2 (ζ - om / 2) / t2 (ζ - om / 2)))
      (2 * (gamU u w)⁻¹ * gam u w) (((u : ℂ) + (w : ℂ) * I) / 2) := by
  let z : ℂ := ((u : ℂ) + (w : ℂ) * I) / 2
  have ht2z : t2 (z - om / 2) ≠ 0 := by
    rw [show z - om / 2 = ((u : ℂ) + (w : ℂ) * I + ((-om : ℝ) : ℂ)) / 2 by dsimp [z]; push_cast; ring]
    exact t2_half_ne u hw0 hw1 (-om)
  have ht1z : t1 (z + om / 2) ≠ 0 := by
    rw [show z + om / 2 = ((u : ℂ) + (w : ℂ) * I + (om : ℂ)) / 2 by dsimp [z]; ring]
    exact t1_half_ne u hw0 hw1 om
  have h1 : HasDerivAt (fun ζ : ℂ => (t2Rdd om / t2R om : ℂ) * ζ) (t2Rdd om / t2R om : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (t2Rdd om / t2R om : ℂ)
  have h2 := (hasDerivAt_comp_sub_c (differentiable_deriv_c differentiable_t2) (om / 2) z).div
    (hasDerivAt_comp_sub_c differentiable_t2 (om / 2) z) ht2z
  refine ((h1.sub h2).const_mul (cB : ℂ)).congr_deriv ?_
  have hb := bhat_holo_eq z
  have hg : gam u w = -I * (R_om : ℂ) * t1 (z - 3 * om / 2) / t1 (z + om / 2) := by
    dsimp [gam, z]; congr 2 <;> congr 1 <;> ring
  have hgu : gamU u w = -I * (t2 (z - om / 2) / t1 (z + om / 2)) ^ 2 := by
    dsimp [gamU, z]; congr 2 <;> congr 1 <;> ring
  have hquot : 2 * (-I * (t2 (z - om / 2) / t1 (z + om / 2)) ^ 2)⁻¹ *
      (-I * (R_om : ℂ) * t1 (z - 3 * om / 2) / t1 (z + om / 2)) =
      2 * (R_om : ℂ) * t1 (z + om / 2) * t1 (z - 3 * om / 2) / t2 (z - om / 2) ^ 2 := by
    rw [div_pow]
    field_simp [ht2z, ht1z, I_ne_zero]
  rw [hg, hgu, hquot, hb, mul_div_assoc]
  congr 1
  have hsq : deriv t2 (z - om / 2) * deriv t2 (z - om / 2) = deriv t2 (z - om / 2) ^ 2 := by ring
  rw [hsq]
  have ht2z2 : t2 (z - om / 2) ^ 2 ≠ 0 := pow_ne_zero 2 ht2z
  conv_rhs => rw [sub_div, mul_div_cancel_right₀ _ ht2z2]

lemma hasDerivAt_Bhat_u (u : ℝ) {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) :
    HasDerivAt (fun t : ℝ => Bhat t w) (((gamU u w)⁻¹ * gam u w).im) u := by
  have hf := hasDerivAt_bhat_holo u hw0 hw1
  have hz : HasDerivAt (fun t : ℝ => ((t : ℂ) + (w : ℂ) * I) / 2) (1 / 2 : ℂ) u :=
    (((hasDerivAt_id u).ofReal_comp.add_const ((w : ℂ) * I)).div_const 2).congr_deriv (by simp)
  have hcomp0 := (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hz
  change HasDerivAt (fun t : ℝ =>
      (cB : ℂ) * ((t2Rdd om / t2R om : ℂ) * (((t : ℂ) + (w : ℂ) * I) / 2) -
        deriv t2 ((((t : ℂ) + (w : ℂ) * I) / 2) - om / 2) /
          t2 ((((t : ℂ) + (w : ℂ) * I) / 2) - om / 2)))
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (2 * (gamU u w)⁻¹ * gam u w)) (1 / 2)) u at hcomp0
  have hd_eq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (2 * (gamU u w)⁻¹ * gam u w)) (1 / 2) =
      (gamU u w)⁻¹ * gam u w := by simp; ring
  have hcomp : HasDerivAt (fun t : ℝ =>
      (cB : ℂ) * ((t2Rdd om / t2R om : ℂ) * (((t : ℂ) + (w : ℂ) * I) / 2) -
        deriv t2 ((((t : ℂ) + (w : ℂ) * I) / 2) - om / 2) /
          t2 ((((t : ℂ) + (w : ℂ) * I) / 2) - om / 2)))
      ((gamU u w)⁻¹ * gam u w) u := hd_eq ▸ hcomp0
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hcomp
  change HasDerivAt (fun t : ℝ =>
      ((cB : ℂ) * ((t2Rdd om / t2R om : ℂ) * (((t : ℂ) + (w : ℂ) * I) / 2) -
        deriv t2 ((((t : ℂ) + (w : ℂ) * I) / 2) - om / 2) /
          t2 ((((t : ℂ) + (w : ℂ) * I) / 2) - om / 2))).im)
      (((gamU u w)⁻¹ * gam u w).im) u at him
  have heq : (fun t : ℝ =>
      ((cB : ℂ) * ((t2Rdd om / t2R om : ℂ) * (((t : ℂ) + (w : ℂ) * I) / 2) -
        deriv t2 ((((t : ℂ) + (w : ℂ) * I) / 2) - om / 2) /
          t2 ((((t : ℂ) + (w : ℂ) * I) / 2) - om / 2))).im) = fun t : ℝ => Bhat t w := by
    funext t
    have harg : (((t : ℂ) + (w : ℂ) * I) / 2) - om / 2 = ((t : ℂ) + (w : ℂ) * I - om) / 2 := by ring
    have hre : ((t2Rdd om / t2R om : ℂ) * (((t : ℂ) + (w : ℂ) * I) / 2)).im =
        (t2Rdd om / t2R om) * (w / 2) := by
      have : ((t2Rdd om / t2R om : ℝ) : ℂ) = (t2Rdd om / t2R om : ℂ) := by push_cast; rfl
      rw [← this, Complex.im_ofReal_mul]; simp
    rw [show (cB : ℂ) * _ = ((cB : ℝ) : ℂ) * _ from rfl, Complex.im_ofReal_mul, Complex.sub_im, hre, harg]
    rfl
  rw [← heq]; exact him

lemma hasDerivAt_Bhat_w (u : ℝ) {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) :
    HasDerivAt (fun t : ℝ => Bhat u t) ((I * (gamU u w)⁻¹ * gam u w).im) w := by
  have hf := hasDerivAt_bhat_holo u hw0 hw1
  have hz : HasDerivAt (fun t : ℝ => ((u : ℂ) + (t : ℂ) * I) / 2) (I / 2 : ℂ) w :=
    ((((hasDerivAt_id w).ofReal_comp.mul_const I).const_add (u : ℂ)).div_const 2).congr_deriv (by simp)
  have hcomp0 := (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt w hz
  change HasDerivAt (fun t : ℝ =>
      (cB : ℂ) * ((t2Rdd om / t2R om : ℂ) * (((u : ℂ) + (t : ℂ) * I) / 2) -
        deriv t2 ((((u : ℂ) + (t : ℂ) * I) / 2) - om / 2) /
          t2 ((((u : ℂ) + (t : ℂ) * I) / 2) - om / 2)))
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (2 * (gamU u w)⁻¹ * gam u w)) (I / 2)) w at hcomp0
  have hd_eq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (2 * (gamU u w)⁻¹ * gam u w)) (I / 2) =
      I * (gamU u w)⁻¹ * gam u w := by simp; ring
  have hcomp : HasDerivAt (fun t : ℝ =>
      (cB : ℂ) * ((t2Rdd om / t2R om : ℂ) * (((u : ℂ) + (t : ℂ) * I) / 2) -
        deriv t2 ((((u : ℂ) + (t : ℂ) * I) / 2) - om / 2) /
          t2 ((((u : ℂ) + (t : ℂ) * I) / 2) - om / 2)))
      (I * (gamU u w)⁻¹ * gam u w) w := hd_eq ▸ hcomp0
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt w hcomp
  change HasDerivAt (fun t : ℝ =>
      ((cB : ℂ) * ((t2Rdd om / t2R om : ℂ) * (((u : ℂ) + (t : ℂ) * I) / 2) -
        deriv t2 ((((u : ℂ) + (t : ℂ) * I) / 2) - om / 2) /
          t2 ((((u : ℂ) + (t : ℂ) * I) / 2) - om / 2))).im)
      ((I * (gamU u w)⁻¹ * gam u w).im) w at him
  have heq : (fun t : ℝ =>
      ((cB : ℂ) * ((t2Rdd om / t2R om : ℂ) * (((u : ℂ) + (t : ℂ) * I) / 2) -
        deriv t2 ((((u : ℂ) + (t : ℂ) * I) / 2) - om / 2) /
          t2 ((((u : ℂ) + (t : ℂ) * I) / 2) - om / 2))).im) = fun t : ℝ => Bhat u t := by
    funext t
    have harg : (((u : ℂ) + (t : ℂ) * I) / 2) - om / 2 = ((u : ℂ) + (t : ℂ) * I - om) / 2 := by ring
    have hre : ((t2Rdd om / t2R om : ℂ) * (((u : ℂ) + (t : ℂ) * I) / 2)).im =
        (t2Rdd om / t2R om) * (t / 2) := by
      have : ((t2Rdd om / t2R om : ℝ) : ℂ) = (t2Rdd om / t2R om : ℂ) := by push_cast; rfl
      rw [← this, Complex.im_ofReal_mul]; simp
    rw [show (cB : ℂ) * _ = ((cB : ℝ) : ℂ) * _ from rfl, Complex.im_ofReal_mul, Complex.sub_im, hre, harg]
    rfl
  rw [← heq]; exact him

lemma sC_sub_eq_sq {f : ℂ → ℂ} {r : ℂ} (hf : Differentiable ℂ f)
    (hf_pi : ∀ z, f (z + Real.pi) ^ 2 = f z ^ 2)
    (hf_tau : ∀ z, f (z + Real.pi * tau0) ^ 2 = q0⁻¹ ^ 2 * exp (-4 * z * I) * f z ^ 2)
    (hf_even : ∀ z, f (-z) ^ 2 = f z ^ 2)
    (hf_half : f (Real.pi / 2) ^ 2 ≠ 0)
    {z₀ : ℂ} (hz₀ : t2 z₀ ^ 2 ≠ 0)
    (hf_val : (-t1 (z₀ - om) * t1 (z₀ + om) + (t2 om) ^ 2 / f (Real.pi / 2) ^ 2 * f z₀ ^ 2) / t2 z₀ ^ 2 = r)
    (z : ℂ) :
    -t1 (z - om) * t1 (z + om) - r * t2 z ^ 2 = -(t2 om / f (Real.pi / 2)) ^ 2 * f z ^ 2 := by
  let A : ℂ → ℂ := fun w => -t1 (w - om) * t1 (w + om) + t2 om ^ 2 / f (Real.pi / 2) ^ 2 * f w ^ 2
  let B : ℂ → ℂ := fun w => t2 w ^ 2
  have hA_diff : Differentiable ℂ A := by
    dsimp [A]
    exact ((differentiable_t1.comp (differentiable_id.sub_const _)).neg.mul
      (differentiable_t1.comp (differentiable_id.add_const _))).add ((hf.pow 2).const_mul _)
  have hB_diff : Differentiable ℂ B := differentiable_t2.pow 2
  have hper1_A (w : ℂ) : A (w + Real.pi) = A w := by
    simp only [A, show w + Real.pi - om = (w - om) + Real.pi by ring,
      show w + Real.pi + om = (w + om) + Real.pi by ring, t1_add_pi, hf_pi]; ring
  have hper1_B (w : ℂ) : B (w + Real.pi) = B w := by simp only [B, t2_add_pi]; ring
  have hper2_A (w : ℂ) : A (w + Real.pi * tau0) = q0⁻¹ ^ 2 * exp (-4 * w * I) * A w := by
    simp only [A, show w + Real.pi * tau0 - om = (w - om) + Real.pi * tau0 by ring,
      show w + Real.pi * tau0 + om = (w + om) + Real.pi * tau0 by ring, t1_add_pi_tau, hf_tau]
    have he : exp (-2 * (w - om) * I) * exp (-2 * (w + om) * I) = exp (-4 * w * I) := by
      rw [← exp_add]; congr 1; ring
    linear_combination -t1 (w - om) * t1 (w + om) * q0⁻¹ ^ 2 * he
  have hper2_B (w : ℂ) : B (w + Real.pi * tau0) = q0⁻¹ ^ 2 * exp (-4 * w * I) * B w := by
    simp only [B, t2_add_pi_tau]
    have he : exp (-2 * w * I) ^ 2 = exp (-4 * w * I) := by rw [sq, ← exp_add]; congr 1; ring
    calc (q0⁻¹ * exp (-2 * w * I) * t2 w) ^ 2 = q0⁻¹ ^ 2 * exp (-2 * w * I) ^ 2 * t2 w ^ 2 := by ring
      _ = q0⁻¹ ^ 2 * exp (-4 * w * I) * t2 w ^ 2 := by rw [he]
  have hA_lat (k l : ℤ) (v : ℂ) :
      A (v + (k : ℂ) * Real.pi + (l : ℂ) * (Real.pi * tau0)) = 0 ↔ A v = 0 := by
    have hpi (u : ℂ) (m : ℤ) : A (u + (m : ℂ) * Real.pi) = A u := by
      induction m using Int.induction_on with
      | zero => simp
      | succ s ih => rw [show u + (((s : ℤ) + 1 : ℤ) : ℂ) * Real.pi = (u + (((s : ℤ) : ℂ) * Real.pi)) + Real.pi by push_cast; ring, hper1_A, ih]
      | pred s ih =>
        have h := hper1_A (u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * Real.pi)
        rw [show u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * Real.pi + Real.pi = u + ((-(s : ℤ) : ℤ) : ℂ) * Real.pi by push_cast; ring] at h
        exact h.symm.trans ih
    have htau (u : ℂ) (m : ℤ) : A (u + (m : ℂ) * (Real.pi * tau0)) = 0 ↔ A u = 0 := by
      induction m using Int.induction_on with
      | zero => simp
      | succ s ih =>
        rw [show u + (((s : ℤ) + 1 : ℤ) : ℂ) * (Real.pi * tau0) = (u + (((s : ℤ) : ℂ) * (Real.pi * tau0))) + Real.pi * tau0 by push_cast; ring, hper2_A]
        have hne : q0⁻¹ ^ 2 * exp (-4 * (u + (((s : ℤ) : ℂ) * (Real.pi * tau0))) * I) ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 (inv_ne_zero q0_ne_zero)) (exp_ne_zero _)
        exact (mul_eq_zero.trans (or_iff_right hne)).trans ih
      | pred s ih =>
        have h := hper2_A (u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0))
        rw [show u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0) + Real.pi * tau0 = u + ((-(s : ℤ) : ℤ) : ℂ) * (Real.pi * tau0) by push_cast; ring] at h
        have hne : q0⁻¹ ^ 2 * exp (-4 * (u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0)) * I) ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 (inv_ne_zero q0_ne_zero)) (exp_ne_zero _)
        exact (mul_eq_zero.trans (or_iff_right hne)).symm.trans (by rw [← h]; exact ih)
    rw [htau, hpi]
  have hA0 : A (Real.pi / 2) = 0 := by
    simp only [A, show (Real.pi : ℂ) / 2 - om = -(om : ℂ) + Real.pi / 2 by ring,
      show (Real.pi : ℂ) / 2 + om = (om : ℂ) + Real.pi / 2 by ring,
      t1_add_pi_div_two, t2_neg, div_mul_cancel₀ _ hf_half]; ring
  have hdA0 : deriv A (Real.pi / 2) = 0 := by
    have hf_sh (ζ : ℂ) : f (Real.pi / 2 + ζ) ^ 2 = f (Real.pi / 2 - ζ) ^ 2 := by
      have h1 := hf_pi (Real.pi / 2 - ζ - Real.pi)
      have h2 := hf_even (Real.pi / 2 + ζ)
      rw [show (Real.pi : ℂ) / 2 - ζ - Real.pi + Real.pi = Real.pi / 2 - ζ by ring] at h1
      rw [show -(Real.pi / 2 + ζ) = Real.pi / 2 - ζ - Real.pi by ring] at h2
      exact (h1.trans h2).symm
    have hev (ζ : ℂ) : A (Real.pi / 2 + ζ) = A (Real.pi / 2 - ζ) := by
      simp only [A,
        show (Real.pi : ℂ) / 2 + ζ - om = (ζ - om) + Real.pi / 2 by ring,
        show (Real.pi : ℂ) / 2 + ζ + om = (ζ + om) + Real.pi / 2 by ring,
        show (Real.pi : ℂ) / 2 - ζ - om = (-(ζ + om)) + Real.pi / 2 by ring,
        show (Real.pi : ℂ) / 2 - ζ + om = (-(ζ - om)) + Real.pi / 2 by ring,
        t1_add_pi_div_two, t2_neg, hf_sh]; ring
    have hd1 : HasDerivAt (fun ζ => A (Real.pi / 2 + ζ)) (deriv A (Real.pi / 2)) 0 := by
      simpa [add_comm] using hasDerivAt_comp_add_c hA_diff (Real.pi / 2) 0
    have hd2 : HasDerivAt (fun ζ => A (Real.pi / 2 - ζ)) (-deriv A (Real.pi / 2)) 0 := by
      have hg : Differentiable ℂ (fun u => A (u + Real.pi / 2)) :=
        hA_diff.comp (differentiable_id.add_const _)
      have := hasDerivAt_comp_neg_c hg 0
      rw [deriv_comp_add_const_c hA_diff _ (-0)] at this
      simpa [sub_eq_add_neg, add_comm] using this
    rw [show (fun ζ => A (Real.pi / 2 + ζ)) = fun ζ => A (Real.pi / 2 - ζ) from funext hev] at hd1
    linear_combination (hd1.unique hd2) / 2
  have hB_zero (w : ℂ) (hw : B w = 0) :
      A w = 0 ∧ deriv A w = 0 ∧ deriv B w = 0 ∧ deriv (deriv B) w ≠ 0 := by
    have ht2z : t2 w = 0 := eq_zero_of_pow_eq_zero hw
    obtain ⟨m, n, hmn⟩ := (t2_zero_iff w).mp ht2z
    have hdAz : deriv A w = 0 := by
      have hAp_d (u : ℂ) : deriv A (u + Real.pi) = deriv A u := by
        rw [← deriv_comp_add_const_c hA_diff Real.pi u]
        exact congrArg (fun g => deriv g u) (funext hper1_A)
      have hAq_d (u : ℂ) (hau : A u = 0) :
          deriv A (u + Real.pi * tau0) = q0⁻¹ ^ 2 * exp (-4 * u * I) * deriv A u := by
        rw [← deriv_comp_add_const_c hA_diff (Real.pi * tau0) u,
          show (fun y => A (y + Real.pi * tau0)) =
            fun y => q0⁻¹ ^ 2 * exp (-4 * y * I) * A y from funext hper2_A]
        have he : HasDerivAt (fun y : ℂ => q0⁻¹ ^ 2 * exp (-4 * y * I))
            ((-4 * I) * q0⁻¹ ^ 2 * exp (-4 * u * I)) u := by
          have ha : HasDerivAt (fun y : ℂ => -4 * y * I) (-4 * I) u := by
            simpa [mul_assoc] using ((hasDerivAt_id u).const_mul (-4 : ℂ)).mul_const I
          exact ((Complex.hasDerivAt_exp _ |>.comp u ha).const_mul (q0⁻¹ ^ 2)).congr_deriv (by ring)
        have hprod := (he.mul (hA_diff u).hasDerivAt).deriv
        change deriv (fun y => q0⁻¹ ^ 2 * exp (-4 * y * I) * A y) u = _ at hprod
        rw [hprod, hau]; ring
      have hpi_d (u : ℂ) (k : ℤ) : deriv A (u + (k : ℂ) * Real.pi) = deriv A u := by
        induction k using Int.induction_on with
        | zero => simp
        | succ s ih => rw [show u + (((s : ℤ) + 1 : ℤ) : ℂ) * Real.pi = (u + (((s : ℤ) : ℂ) * Real.pi)) + Real.pi by push_cast; ring, hAp_d, ih]
        | pred s ih =>
          have h := hAp_d (u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * Real.pi)
          rw [show u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * Real.pi + Real.pi = u + ((-(s : ℤ) : ℤ) : ℂ) * Real.pi by push_cast; ring] at h
          exact h.symm.trans ih
      have htau_d (u : ℂ) (hu : A u = 0) (k : ℤ) :
          A (u + (k : ℂ) * (Real.pi * tau0)) = 0 ∧ (deriv A (u + (k : ℂ) * (Real.pi * tau0)) = 0 ↔ deriv A u = 0) := by
        induction k using Int.induction_on with
        | zero => simp [hu]
        | succ s ih =>
          have hA_sh : A (u + (((s : ℤ) + 1 : ℤ) : ℂ) * (Real.pi * tau0)) = 0 := by
            rw [show u + (((s : ℤ) + 1 : ℤ) : ℂ) * (Real.pi * tau0) = (u + (((s : ℤ) : ℂ) * (Real.pi * tau0))) + Real.pi * tau0 by push_cast; ring]
            simpa using (hA_lat 0 1 _).mpr ih.1
          refine ⟨hA_sh, ?_⟩
          rw [show u + (((s : ℤ) + 1 : ℤ) : ℂ) * (Real.pi * tau0) = (u + (((s : ℤ) : ℂ) * (Real.pi * tau0))) + Real.pi * tau0 by push_cast; ring,
            hAq_d _ ih.1]
          have hne : q0⁻¹ ^ 2 * exp (-4 * (u + (((s : ℤ) : ℂ) * (Real.pi * tau0))) * I) ≠ 0 :=
            mul_ne_zero (pow_ne_zero 2 (inv_ne_zero q0_ne_zero)) (exp_ne_zero _)
          exact (mul_eq_zero.trans (or_iff_right hne)).trans ih.2
        | pred s ih =>
          have hA_sh : A (u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0)) = 0 := by
            apply (hA_lat 0 1 _).mp
            rw [show u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0) + ((0 : ℤ) : ℂ) * (Real.pi : ℂ) + ((1 : ℤ) : ℂ) * (Real.pi * tau0) =
              u + ((-(s : ℤ) : ℤ) : ℂ) * (Real.pi * tau0) by push_cast; ring]
            exact ih.1
          refine ⟨hA_sh, ?_⟩
          have hd_sh := hAq_d (u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0)) hA_sh
          rw [show u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0) + Real.pi * tau0 = u + ((-(s : ℤ) : ℤ) : ℂ) * (Real.pi * tau0) by push_cast; ring] at hd_sh
          have hne : q0⁻¹ ^ 2 * exp (-4 * (u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0)) * I) ≠ 0 :=
            mul_ne_zero (pow_ne_zero 2 (inv_ne_zero q0_ne_zero)) (exp_ne_zero _)
          rw [← ih.2, hd_sh]; exact (mul_eq_zero.trans (or_iff_right hne)).symm
      rw [hmn]
      have hAm : A (Real.pi / 2 + (m : ℂ) * Real.pi) = 0 := by simpa using (hA_lat m 0 _).mpr hA0
      exact (htau_d _ hAm n).2.mpr (by rw [hpi_d]; exact hdA0)
    have hdB (u : ℂ) : deriv B u = 2 * t2 u * deriv t2 u :=
      (((differentiable_t2 u).hasDerivAt.pow 2).congr_deriv (by ring)).deriv
    have hd2B : deriv (deriv B) w = 2 * deriv t2 w ^ 2 + 2 * t2 w * deriv (deriv t2) w := by
      rw [show deriv B = fun u => 2 * t2 u * deriv t2 u from funext hdB]
      exact ((((differentiable_t2 w).hasDerivAt.const_mul 2).mul
        (differentiable_deriv_c differentiable_t2 w).hasDerivAt).congr_deriv (by ring)).deriv
    have hdbz : deriv B w = 0 := by rw [hdB, ht2z, mul_zero, zero_mul]
    have hd2bz : deriv (deriv B) w ≠ 0 := by
      rw [hd2B, ht2z, mul_zero, zero_mul, add_zero]
      have ht2d_ne : deriv t2 w ≠ 0 := by
        rw [hmn, show (Real.pi : ℂ) / 2 + (m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0) =
            ((m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0)) + Real.pi / 2 by ring,
          t2_deriv_add_pi_div_two, neg_ne_zero]
        exact t1_deriv_eq_of_zero.mpr deriv_t1_zero_ne
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 ht2d_ne)
    exact ⟨by rw [hmn]; exact (hA_lat m n _).mpr hA0, hdAz, hdbz, hd2bz⟩
  have hid := eq_of_double_zeros_div hA_diff hB_diff hB_zero
    (fun w _ => by rw [hper1_A, hper1_B])
    (fun w _ => by
      have hne : q0⁻¹ ^ 2 * exp (-4 * w * I) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 (inv_ne_zero q0_ne_zero)) (exp_ne_zero _)
      rw [hper2_A, hper2_B, mul_div_mul_left _ _ hne])
    hz₀ hf_val z
  dsimp only [A, B] at hid
  rw [div_pow]
  linear_combination hid

lemma sC_sub_r1C {z : ℂ} (hz : t2 z ≠ 0) :
    sC z - r1C = -(t2 om / t2 0) ^ 2 * (t1 z / t2 z) ^ 2 := by
  have h := sC_sub_eq_sq (f := t1) (r := r1C) differentiable_t1
    (fun w => by rw [t1_add_pi]; ring)
    (fun w => by
      rw [t1_add_pi_tau]
      have he : exp (-2 * w * I) ^ 2 = exp (-4 * w * I) := by rw [sq, ← exp_add]; congr 1; ring
      calc (-q0⁻¹ * exp (-2 * w * I) * t1 w) ^ 2 = q0⁻¹ ^ 2 * exp (-2 * w * I) ^ 2 * t1 w ^ 2 := by ring
        _ = q0⁻¹ ^ 2 * exp (-4 * w * I) * t1 w ^ 2 := by rw [he])
    (fun w => by rw [t1_neg]; ring)
    (by rw [show (Real.pi : ℂ) / 2 = 0 + Real.pi / 2 by ring, t1_add_pi_div_two]; exact pow_ne_zero 2 t2_zero_ne)
    (z₀ := 0) (pow_ne_zero 2 t2_zero_ne)
    (by simp only [zero_sub, zero_add, t1_neg, t1_zero, sq, mul_zero, add_zero, r1C]; field_simp [t2_zero_ne])
    z
  rw [show (Real.pi : ℂ) / 2 = 0 + Real.pi / 2 by ring, t1_add_pi_div_two] at h
  dsimp [sC]; field_simp [hz]; linear_combination h

lemma sC_sub_r2C {z : ℂ} (hz : t2 z ≠ 0) :
    sC z - r2C = -(t2 om / t4 0) ^ 2 * (t3 z / t2 z) ^ 2 := by
  have ht2z0 : t2 ((Real.pi : ℂ) / 2 + Real.pi * tau0 / 2) ^ 2 ≠ 0 := by
    rw [show (Real.pi : ℂ) / 2 + Real.pi * tau0 / 2 = (0 + Real.pi * tau0 / 2) + Real.pi / 2 by ring,
      t2_add_pi_div_two, t1_add_half_pi_tau]
    simp [exp_ne_zero, t4_zero_ne]
  have h := sC_sub_eq_sq (f := t3) (r := r2C) differentiable_t3
    (fun w => by rw [t3_add_pi])
    (fun w => by
      rw [t3_add_pi_tau]
      have he : exp (-2 * w * I) ^ 2 = exp (-4 * w * I) := by rw [sq, ← exp_add]; congr 1; ring
      calc (q0⁻¹ * exp (-2 * w * I) * t3 w) ^ 2 = q0⁻¹ ^ 2 * exp (-2 * w * I) ^ 2 * t3 w ^ 2 := by ring
        _ = q0⁻¹ ^ 2 * exp (-4 * w * I) * t3 w ^ 2 := by rw [he])
    (fun w => by rw [t3_neg])
    (by rw [show (Real.pi : ℂ) / 2 = 0 + Real.pi / 2 by ring, t3_add_pi_div_two]; exact pow_ne_zero 2 t4_zero_ne)
    (z₀ := Real.pi / 2 + Real.pi * tau0 / 2) ht2z0 (by
      have ht3z : t3 ((Real.pi : ℂ) / 2 + Real.pi * tau0 / 2) = 0 :=
        (t3_zero_iff _).mpr ⟨0, 0, by simp⟩
      have h1 : t1 ((Real.pi : ℂ) / 2 + Real.pi * tau0 / 2 - om) =
          -I * exp (↑Real.pi * I / 4) * (Real.exp (Real.pi * imTau / 4) : ℂ) * exp ((om : ℂ) * I) * t3 om := by
        rw [show (Real.pi : ℂ) / 2 + Real.pi * tau0 / 2 - om = (-(om : ℂ) + Real.pi * tau0 / 2) + Real.pi / 2 by ring,
          t1_add_pi_div_two, t2_add_half_pi_tau, t3_neg]; simp
      have h2 : t1 ((Real.pi : ℂ) / 2 + Real.pi * tau0 / 2 + om) =
          -I * exp (↑Real.pi * I / 4) * (Real.exp (Real.pi * imTau / 4) : ℂ) * exp (-(om : ℂ) * I) * t3 om := by
        rw [show (Real.pi : ℂ) / 2 + Real.pi * tau0 / 2 + om = ((om : ℂ) + Real.pi * tau0 / 2) + Real.pi / 2 by ring,
          t1_add_pi_div_two, t2_add_half_pi_tau]
      have h3 : t2 ((Real.pi : ℂ) / 2 + Real.pi * tau0 / 2) =
          -exp (↑Real.pi * I / 4) * (Real.exp (Real.pi * imTau / 4) : ℂ) * t4 0 := by
        rw [show (Real.pi : ℂ) / 2 + Real.pi * tau0 / 2 = (0 + Real.pi * tau0 / 2) + Real.pi / 2 by ring,
          t2_add_pi_div_two, t1_add_half_pi_tau]; simp
      rw [show (Real.pi : ℂ) / 2 = 0 + Real.pi / 2 by ring, t3_add_pi_div_two, show (0 : ℂ) + Real.pi / 2 + Real.pi * tau0 / 2 = Real.pi / 2 + Real.pi * tau0 / 2 by ring, ht3z, h1, h2, h3]
      have hfac : exp (↑Real.pi * I / 4) * (Real.exp (Real.pi * imTau / 4) : ℂ) ≠ 0 :=
        mul_ne_zero (exp_ne_zero _) (by exact_mod_cast (Real.exp_pos _).ne')
      have hec : exp ((om : ℂ) * I) * exp (-(om : ℂ) * I) = 1 := by rw [← exp_add]; simp
      dsimp [r2C]; field_simp [hfac, t4_zero_ne]
      rw [I_sq, show exp (I * (om : ℂ)) = exp ((om : ℂ) * I) by congr 1; ring,
        show exp (-(I * (om : ℂ))) = exp (-(om : ℂ) * I) by congr 1; ring,
        show exp (I * (Real.pi : ℂ) / 4) = exp ((Real.pi : ℂ) * I / 4) by congr 1; ring]
      have hE : ∀ a b : ℂ, a * exp ((om : ℂ) * I) * b * exp (-(om : ℂ) * I) = a * b :=
        fun a b => by linear_combination a * b * hec
      simp only [hE]
      ring)
    z
  rw [show (Real.pi : ℂ) / 2 = 0 + Real.pi / 2 by ring, t3_add_pi_div_two] at h
  dsimp [sC]; field_simp [hz]; linear_combination h

lemma sC_sub_r3C {z : ℂ} (hz : t2 z ≠ 0) :
    sC z - r3C = -(t2 om / t3 0) ^ 2 * (t4 z / t2 z) ^ 2 := by
  have ht2z0 : t2 ((Real.pi : ℂ) * tau0 / 2) ^ 2 ≠ 0 := by
    rw [show (Real.pi : ℂ) * tau0 / 2 = 0 + Real.pi * tau0 / 2 by ring, t2_add_half_pi_tau]
    simp [I_ne_zero, exp_ne_zero, t3_zero_ne]
  have h := sC_sub_eq_sq (f := t4) (r := r3C) differentiable_t4
    (fun w => by rw [t4_add_pi])
    (fun w => by
      rw [t4_add_pi_tau]
      have he : exp (-2 * w * I) ^ 2 = exp (-4 * w * I) := by rw [sq, ← exp_add]; congr 1; ring
      calc (-q0⁻¹ * exp (-2 * w * I) * t4 w) ^ 2 = q0⁻¹ ^ 2 * exp (-2 * w * I) ^ 2 * t4 w ^ 2 := by ring
        _ = q0⁻¹ ^ 2 * exp (-4 * w * I) * t4 w ^ 2 := by rw [he])
    (fun w => by rw [t4_neg])
    (by rw [show (Real.pi : ℂ) / 2 = 0 + Real.pi / 2 by ring, t4_add_pi_div_two]; exact pow_ne_zero 2 t3_zero_ne)
    (z₀ := Real.pi * tau0 / 2) ht2z0 (by
      have ht4z : t4 ((Real.pi : ℂ) * tau0 / 2) = 0 :=
        (t4_zero_iff _).mpr ⟨0, 0, by simp⟩
      have h1 : t1 ((Real.pi : ℂ) * tau0 / 2 - om) =
          exp (↑Real.pi * I / 4) * (Real.exp (Real.pi * imTau / 4) : ℂ) * exp ((om : ℂ) * I) * t4 om := by
        rw [show (Real.pi : ℂ) * tau0 / 2 - om = -(om : ℂ) + Real.pi * tau0 / 2 by ring,
          t1_add_half_pi_tau, t4_neg]; simp
      have h2 : t1 ((Real.pi : ℂ) * tau0 / 2 + om) =
          exp (↑Real.pi * I / 4) * (Real.exp (Real.pi * imTau / 4) : ℂ) * exp (-(om : ℂ) * I) * t4 om := by
        rw [show (Real.pi : ℂ) * tau0 / 2 + om = (om : ℂ) + Real.pi * tau0 / 2 by ring,
          t1_add_half_pi_tau]
      have h3 : t2 ((Real.pi : ℂ) * tau0 / 2) =
          -I * exp (↑Real.pi * I / 4) * (Real.exp (Real.pi * imTau / 4) : ℂ) * t3 0 := by
        rw [show (Real.pi : ℂ) * tau0 / 2 = 0 + Real.pi * tau0 / 2 by ring,
          t2_add_half_pi_tau]; simp
      rw [show (Real.pi : ℂ) / 2 = 0 + Real.pi / 2 by ring, t4_add_pi_div_two, ht4z, h1, h2, h3]
      have hfac : exp (↑Real.pi * I / 4) * (Real.exp (Real.pi * imTau / 4) : ℂ) ≠ 0 :=
        mul_ne_zero (exp_ne_zero _) (by exact_mod_cast (Real.exp_pos _).ne')
      have hec : exp ((om : ℂ) * I) * exp (-(om : ℂ) * I) = 1 := by rw [← exp_add]; simp
      dsimp [r3C]; field_simp [hfac, t3_zero_ne]
      rw [I_sq, show exp (I * (om : ℂ)) = exp ((om : ℂ) * I) by congr 1; ring,
        show exp (-(I * (om : ℂ))) = exp (-(om : ℂ) * I) by congr 1; ring]
      linear_combination -exp ((Real.pi : ℂ) * I / 4) ^ 2 * (Real.exp (Real.pi * imTau / 4) : ℂ) ^ 2 *
        t4 om ^ 2 * t3 0 ^ 2 * hec)
    z
  rw [show (Real.pi : ℂ) / 2 = 0 + Real.pi / 2 by ring, t4_add_pi_div_two] at h
  dsimp [sC]; field_simp [hz]; linear_combination h

lemma wronskian_t1_t2 (z : ℂ) :
    deriv t1 z * t2 z - t1 z * deriv t2 z = (deriv t1 0 * t2 0 / (t3 0 * t4 0)) * t3 z * t4 z := by
  let A : ℂ → ℂ := fun w => deriv t1 w * t2 w - t1 w * deriv t2 w
  let B : ℂ → ℂ := fun w => t3 w * t4 w
  have hA_diff : Differentiable ℂ A :=
    ((differentiable_deriv_c differentiable_t1).mul differentiable_t2).sub
      (differentiable_t1.mul (differentiable_deriv_c differentiable_t2))
  have hB_diff : Differentiable ℂ B := differentiable_t3.mul differentiable_t4
  have hper1_A (w : ℂ) : A (w + Real.pi) = A w := by
    simp only [A, t1_add_pi, t2_add_pi, t1_deriv_add_pi, t2_deriv_add_pi]; ring
  have hper1_B (w : ℂ) : B (w + Real.pi) = B w := by simp only [B, t3_add_pi, t4_add_pi]
  have hper2_A (w : ℂ) : A (w + Real.pi * tau0) = -q0⁻¹ ^ 2 * exp (-4 * w * I) * A w := by
    simp only [A, t1_add_pi_tau, t2_add_pi_tau, t1_deriv_add_pi_tau, t2_deriv_add_pi_tau]
    have he : exp (-2 * w * I) * exp (-2 * w * I) = exp (-4 * w * I) := by
      rw [← exp_add]; congr 1; ring
    linear_combination -(deriv t1 w * t2 w - t1 w * deriv t2 w) * q0⁻¹ ^ 2 * he
  have hper2_B (w : ℂ) : B (w + Real.pi * tau0) = -q0⁻¹ ^ 2 * exp (-4 * w * I) * B w := by
    simp only [B, t3_add_pi_tau, t4_add_pi_tau]
    have he : exp (-2 * w * I) * exp (-2 * w * I) = exp (-4 * w * I) := by
      rw [← exp_add]; congr 1; ring
    linear_combination -(t3 w * t4 w) * q0⁻¹ ^ 2 * he
  have hA_lat (k l : ℤ) (v : ℂ) :
      A (v + (k : ℂ) * Real.pi + (l : ℂ) * (Real.pi * tau0)) = 0 ↔ A v = 0 := by
    have hpi (u : ℂ) (r : ℤ) : A (u + (r : ℂ) * Real.pi) = A u := by
      induction r using Int.induction_on with
      | zero => simp
      | succ s ih => rw [show u + (((s : ℤ) + 1 : ℤ) : ℂ) * Real.pi = (u + (((s : ℤ) : ℂ) * Real.pi)) + Real.pi by push_cast; ring, hper1_A, ih]
      | pred s ih =>
        have h := hper1_A (u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * Real.pi)
        rw [show u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * Real.pi + Real.pi = u + ((-(s : ℤ) : ℤ) : ℂ) * Real.pi by push_cast; ring] at h
        exact h.symm.trans ih
    have htau (u : ℂ) (r : ℤ) : A (u + (r : ℂ) * (Real.pi * tau0)) = 0 ↔ A u = 0 := by
      induction r using Int.induction_on with
      | zero => simp
      | succ s ih =>
        rw [show u + (((s : ℤ) + 1 : ℤ) : ℂ) * (Real.pi * tau0) = (u + (((s : ℤ) : ℂ) * (Real.pi * tau0))) + Real.pi * tau0 by push_cast; ring, hper2_A]
        have hne : -q0⁻¹ ^ 2 * exp (-4 * (u + (((s : ℤ) : ℂ) * (Real.pi * tau0))) * I) ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero q0_ne_zero))) (exp_ne_zero _)
        exact (mul_eq_zero.trans (or_iff_right hne)).trans ih
      | pred s ih =>
        have h := hper2_A (u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0))
        rw [show u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0) + Real.pi * tau0 = u + ((-(s : ℤ) : ℤ) : ℂ) * (Real.pi * tau0) by push_cast; ring] at h
        have hne : -q0⁻¹ ^ 2 * exp (-4 * (u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0)) * I) ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero q0_ne_zero))) (exp_ne_zero _)
        exact (mul_eq_zero.trans (or_iff_right hne)).symm.trans (by rw [← h]; exact ih)
    rw [htau, hpi]
  have hd_t1_t2_shift (c : ℂ) (g1 g2 : ℂ → ℂ) (k1 k2 : ℂ)
      (h1 : ∀ u, t1 (u + c) = k1 * exp (-u * I) * g1 u)
      (h2 : ∀ u, t2 (u + c) = k2 * exp (-u * I) * g2 u)
      (hg1 : Differentiable ℂ g1) (hg2 : Differentiable ℂ g2)
      (hd1 : deriv g1 0 = 0) (hd2 : deriv g2 0 = 0) : A c = 0 := by
    have hd1c : deriv t1 c = -I * k1 * g1 0 := by
      rw [show c = 0 + c by simp, ← deriv_comp_add_const_c differentiable_t1 c 0,
        show (fun u => t1 (u + c)) = fun u => k1 * exp (-u * I) * g1 u from funext h1]
      have he : HasDerivAt (fun u : ℂ => k1 * exp (-u * I)) (-I * k1 * exp (-0 * I)) 0 :=
        ((Complex.hasDerivAt_exp _ |>.comp 0 (by simpa using (hasDerivAt_id 0).neg.mul_const I)).const_mul k1).congr_deriv (by ring)
      have hprod := (he.mul (hg1 0).hasDerivAt).deriv
      change deriv (fun u => k1 * exp (-u * I) * g1 u) 0 = _ at hprod
      rw [hprod, hd1]; simp
    have hd2c : deriv t2 c = -I * k2 * g2 0 := by
      rw [show c = 0 + c by simp, ← deriv_comp_add_const_c differentiable_t2 c 0,
        show (fun u => t2 (u + c)) = fun u => k2 * exp (-u * I) * g2 u from funext h2]
      have he : HasDerivAt (fun u : ℂ => k2 * exp (-u * I)) (-I * k2 * exp (-0 * I)) 0 :=
        ((Complex.hasDerivAt_exp _ |>.comp 0 (by simpa using (hasDerivAt_id 0).neg.mul_const I)).const_mul k2).congr_deriv (by ring)
      have hprod := (he.mul (hg2 0).hasDerivAt).deriv
      change deriv (fun u => k2 * exp (-u * I) * g2 u) 0 = _ at hprod
      rw [hprod, hd2]; simp
    have h1c : t1 c = k1 * g1 0 := by simpa using h1 0
    have h2c : t2 c = k2 * g2 0 := by simpa using h2 0
    dsimp [A]; rw [hd1c, hd2c, h1c, h2c]; ring
  have hdt3_0 : deriv t3 0 = 0 := by
    have h := deriv_comp_neg_c differentiable_t3 0
    rw [show (fun w => t3 (-w)) = t3 from funext t3_neg] at h
    simp at h; linear_combination h / 2
  have hdt4_0 : deriv t4 0 = 0 := by
    have h := deriv_comp_neg_c differentiable_t4 0
    rw [show (fun w => t4 (-w)) = t4 from funext t4_neg] at h
    simp at h; linear_combination h / 2
  have hA_t4 : A (Real.pi * tau0 / 2) = 0 :=
    hd_t1_t2_shift (Real.pi * tau0 / 2) t4 t3
      (exp (↑Real.pi * I / 4) * (Real.exp (Real.pi * imTau / 4) : ℂ))
      (-I * exp (↑Real.pi * I / 4) * (Real.exp (Real.pi * imTau / 4) : ℂ))
      (fun u => by simpa [mul_assoc] using t1_add_half_pi_tau u)
      (fun u => by simpa [mul_assoc] using t2_add_half_pi_tau u)
      differentiable_t4 differentiable_t3 hdt4_0 hdt3_0
  have hA_t3 : A (Real.pi / 2 + Real.pi * tau0 / 2) = 0 :=
    hd_t1_t2_shift (Real.pi / 2 + Real.pi * tau0 / 2) t3 t4
      (-I * exp (↑Real.pi * I / 4) * (Real.exp (Real.pi * imTau / 4) : ℂ))
      (-exp (↑Real.pi * I / 4) * (Real.exp (Real.pi * imTau / 4) : ℂ))
      (fun u => by
        rw [show u + (Real.pi / 2 + Real.pi * tau0 / 2) = (u + Real.pi * tau0 / 2) + Real.pi / 2 by ring,
          t1_add_pi_div_two, t2_add_half_pi_tau])
      (fun u => by
        rw [show u + (Real.pi / 2 + Real.pi * tau0 / 2) = (u + Real.pi * tau0 / 2) + Real.pi / 2 by ring,
          t2_add_pi_div_two, t1_add_half_pi_tau]; ring)
      differentiable_t3 differentiable_t4 hdt3_0 hdt4_0
  have hdt4_ne_lat (m n : ℤ) :
      deriv t4 (Real.pi * tau0 / 2 + (m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0)) ≠ 0 := by
    have h4_eq_t1 (v : ℂ) : t4 (v + Real.pi * tau0 / 2) =
        I * (Real.exp (Real.pi * imTau / 4) : ℂ) * exp (-v * I) * t1 v := by
      have h1 := t1_add_half_pi_tau (v + Real.pi * tau0 / 2)
      rw [show v + Real.pi * tau0 / 2 + Real.pi * tau0 / 2 = v + Real.pi * tau0 by ring, t1_add_pi_tau] at h1
      have hq : -q0⁻¹ = I * (Real.exp (Real.pi * imTau) : ℂ) := by
        have hr : (Real.exp (Real.pi * imTau) : ℂ) = (r0 : ℂ)⁻¹ := by
          rw [r0, ← Complex.ofReal_inv, ← Real.exp_neg]; congr 2; ring
        rw [hr, q0, mul_inv, inv_I]; ring
      have he_eq : exp (-(Real.pi * tau0 / 2) * I) =
          exp (-↑Real.pi * I / 4) * (Real.exp (Real.pi * imTau / 2) : ℂ) := by
        rw [show -(Real.pi * tau0 / 2) * I = (-↑Real.pi * I / 4) + ((Real.pi * imTau / 2 : ℝ) : ℂ) by
          dsimp [tau0]; push_cast; ring_nf; rw [I_sq]; ring, exp_add, Complex.ofReal_exp]
      have hfac : exp (↑Real.pi * I / 4) * (Real.exp (Real.pi * imTau / 4) : ℂ) *
          exp (-(v + Real.pi * tau0 / 2) * I) =
          (Real.exp (3 * Real.pi * imTau / 4) : ℂ) * exp (-v * I) := by
        rw [show -(v + Real.pi * tau0 / 2) * I = -v * I + -(Real.pi * tau0 / 2) * I by ring,
          exp_add, he_eq]
        have hp1 : exp (↑Real.pi * I / 4) * exp (-↑Real.pi * I / 4) = 1 := by rw [← exp_add]; rw [show (↑Real.pi * I / 4 + -↑Real.pi * I / 4 : ℂ) = 0 by ring, exp_zero]
        have hp2 : (Real.exp (Real.pi * imTau / 4) : ℂ) * (Real.exp (Real.pi * imTau / 2) : ℂ) =
            (Real.exp (3 * Real.pi * imTau / 4) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
        linear_combination (Real.exp (3 * Real.pi * imTau / 4) : ℂ) * exp (-v * I) * hp1 +
          exp (↑Real.pi * I / 4) * exp (-↑Real.pi * I / 4) * exp (-v * I) * hp2
      rw [hfac] at h1
      have hne : (Real.exp (3 * Real.pi * imTau / 4) : ℂ) * exp (-v * I) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') (exp_ne_zero _)
      have hq_exp : (Real.exp (Real.pi * imTau) : ℂ) =
          (Real.exp (3 * Real.pi * imTau / 4) : ℂ) * (Real.exp (Real.pi * imTau / 4) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
      have he2 : exp (-2 * v * I) = exp (-v * I) * exp (-v * I) := by rw [← exp_add]; congr 1; ring
      rw [hq, hq_exp, he2] at h1
      exact mul_left_cancel₀ hne (by linear_combination -h1)
    let w0 : ℂ := (m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0)
    rw [show Real.pi * tau0 / 2 + (m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0) = w0 + Real.pi * tau0 / 2 by
      dsimp [w0]; ring, ← deriv_comp_add_const_c differentiable_t4 (Real.pi * tau0 / 2) w0,
      show (fun v => t4 (v + Real.pi * tau0 / 2)) =
        fun v => I * (Real.exp (Real.pi * imTau / 4) : ℂ) * exp (-v * I) * t1 v from funext h4_eq_t1]
    have he : HasDerivAt (fun v : ℂ => I * (Real.exp (Real.pi * imTau / 4) : ℂ) * exp (-v * I))
        (-I * (I * (Real.exp (Real.pi * imTau / 4) : ℂ) * exp (-w0 * I))) w0 :=
      ((Complex.hasDerivAt_exp _ |>.comp w0 (by simpa using (hasDerivAt_id w0).neg.mul_const I)).const_mul _).congr_deriv (by ring)
    have hprod := (he.mul (differentiable_t1 w0).hasDerivAt).deriv
    change deriv (fun v => I * (Real.exp (Real.pi * imTau / 4) : ℂ) * exp (-v * I) * t1 v) w0 = _ at hprod
    rw [hprod, (t1_zero_iff w0).mpr ⟨m, n, rfl⟩, mul_zero, zero_add]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero
      (by exact_mod_cast (Real.exp_pos _).ne')) (exp_ne_zero _))
      (t1_deriv_eq_of_zero.mpr deriv_t1_zero_ne)
  have hB_zero (w : ℂ) (hw : B w = 0) : A w = 0 ∧ deriv B w ≠ 0 := by
    dsimp [B] at hw
    have hdB : deriv B w = deriv t3 w * t4 w + t3 w * deriv t4 w :=
      ((differentiable_t3 w).hasDerivAt.mul (differentiable_t4 w).hasDerivAt).deriv
    rcases mul_eq_zero.mp hw with h3 | h4
    · obtain ⟨m, n, hmn⟩ := (t3_zero_iff w).mp h3
      have hAz : A w = 0 := by
        rw [hmn, show (Real.pi : ℂ) / 2 + Real.pi * tau0 / 2 + (m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0) =
          (Real.pi / 2 + Real.pi * tau0 / 2) + (m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0) by ring]
        exact (hA_lat m n _).mpr hA_t3
      have ht4w : t4 w ≠ 0 := by
        intro h4'
        obtain ⟨m', n', hmn'⟩ := (t4_zero_iff w).mp h4'
        have hre := congrArg Complex.re (hmn.symm.trans hmn')
        have him := congrArg Complex.im (hmn.symm.trans hmn')
        have hp : 0 < Real.pi * imTau := mul_pos Real.pi_pos (by norm_num [imTau])
        have hn : n = n' := by
          simp [tau0, mul_im, add_im, mul_re, add_re] at him
          have him' := him.resolve_right (by norm_num [imTau]); exact_mod_cast him'
        subst hn
        simp [tau0, mul_re, add_re, mul_im, add_im] at hre
        have : (2 * (m - m') + 1 : ℤ) = 0 := by
          exact_mod_cast (by nlinarith [hre, Real.pi_pos] : (2 * ((m : ℝ) - (m' : ℝ)) + 1) = 0)
        omega
      refine ⟨hAz, ?_⟩
      rw [hdB, h3, zero_mul, add_zero]
      refine mul_ne_zero ?_ ht4w
      rw [hmn, show (Real.pi : ℂ) / 2 + Real.pi * tau0 / 2 + (m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0) =
        (Real.pi * tau0 / 2 + (m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0)) + Real.pi / 2 by ring,
        ← deriv_comp_add_const_c differentiable_t3 (Real.pi / 2),
        show (fun v => t3 (v + Real.pi / 2)) = t4 from funext t3_add_pi_div_two]
      exact hdt4_ne_lat m n
    · obtain ⟨m, n, hmn⟩ := (t4_zero_iff w).mp h4
      have hAz : A w = 0 := by
        rw [hmn]; exact (hA_lat m n _).mpr hA_t4
      have ht3w : t3 w ≠ 0 := by
        intro h3'
        obtain ⟨m', n', hmn'⟩ := (t3_zero_iff w).mp h3'
        have hre := congrArg Complex.re (hmn'.symm.trans hmn)
        have him := congrArg Complex.im (hmn'.symm.trans hmn)
        have hp : 0 < Real.pi * imTau := mul_pos Real.pi_pos (by norm_num [imTau])
        have hn : n' = n := by
          simp [tau0, mul_im, add_im, mul_re, add_re] at him
          have him' := him.resolve_right (by norm_num [imTau]); exact_mod_cast him'
        subst hn
        simp [tau0, mul_re, add_re, mul_im, add_im] at hre
        have : (2 * (m' - m) + 1 : ℤ) = 0 := by
          exact_mod_cast (by nlinarith [hre, Real.pi_pos] : (2 * ((m' : ℝ) - (m : ℝ)) + 1) = 0)
        omega
      refine ⟨hAz, ?_⟩
      rw [hdB, h4, mul_zero, zero_add]
      exact mul_ne_zero ht3w (by rw [hmn]; exact hdt4_ne_lat m n)
  have hB0 : B 0 ≠ 0 := mul_ne_zero t3_zero_ne t4_zero_ne
  have hc0 : A 0 / B 0 = deriv t1 0 * t2 0 / (t3 0 * t4 0) := by simp [A, B, t1_zero]
  have hid := eq_of_simple_zeros_div hA_diff hB_diff hB_zero
    (fun w _ => by rw [hper1_A, hper1_B])
    (fun w _ => by
      have hne : -q0⁻¹ ^ 2 * exp (-4 * w * I) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero q0_ne_zero))) (exp_ne_zero _)
      rw [hper2_A, hper2_B, mul_div_mul_left _ _ hne])
    hB0 hc0 z
  dsimp only [A, B] at hid; rw [hid]; ring


lemma sC_neg (z : ℂ) : sC (-z) = sC z := by
  simp only [sC, show -z - (om : ℂ) = -(z + om) by ring, show -z + (om : ℂ) = -(z - om) by ring,
    t1_neg, t2_neg]; ring

lemma conj_sC (z : ℂ) : starRingEnd ℂ (sC z) = sC (starRingEnd ℂ z) := by
  simp only [sC, map_div₀, map_mul, map_neg, map_pow, conj_t1, conj_t2, map_sub, map_add, conj_ofReal]

lemma conj_half_iw (w : ℝ) : starRingEnd ℂ ((w : ℂ) * I / 2) = -((w : ℂ) * I / 2) := by
  simp [map_div₀, conj_I, conj_ofReal, map_ofNat]; ring

lemma sC_half_iw_eq (w : ℝ) : sC ((w : ℂ) * I / 2) = (sFn w : ℂ) := by
  have hc : starRingEnd ℂ (sC ((w : ℂ) * I / 2)) = sC ((w : ℂ) * I / 2) := by
    rw [conj_sC, conj_half_iw, sC_neg]
  apply Complex.ext
  · simp [sFn]
  · have := congrArg Complex.im hc; simp [sFn] at this ⊢; linarith

lemma t1_t2_t3_t4_half_iw_ne {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) :
    t1 ((w : ℂ) * I / 2) ≠ 0 ∧ t2 ((w : ℂ) * I / 2) ≠ 0 ∧
    t3 ((w : ℂ) * I / 2) ≠ 0 ∧ t4 ((w : ℂ) * I / 2) ≠ 0 := by
  have hp : 0 < Real.pi * imTau := mul_pos Real.pi_pos (by norm_num [imTau])
  refine ⟨by simpa using t1_half_ne 0 hw0 hw1 0, t2_half_iw_ne hw0 hw1, ?_, ?_⟩
  · intro h
    obtain ⟨m, n, hmn⟩ := (t3_zero_iff _).mp h
    have hre := congrArg Complex.re hmn
    have him := congrArg Complex.im hmn
    have hw_eq : w / 2 = ((n : ℝ) + 1 / 2) * (Real.pi * imTau) := by
      simp [tau0, mul_im, add_im, mul_re, add_re, div_ofNat_im] at him; linarith
    have hn0 : -(1 / 2 : ℝ) < (n : ℝ) := by nlinarith [hw0, hw_eq, hp]
    have hn1 : (n : ℝ) < 1 / 2 := by dsimp [wmax] at hw1; nlinarith [hw1, hw_eq, hp]
    have hn : n = 0 := by
      have : -1 < n ∧ n < 1 := ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < n), by exact_mod_cast (by linarith : (n : ℝ) < 1)⟩
      omega
    subst hn
    simp [tau0, mul_re, add_re, mul_im, add_im] at hre
    have : (4 * m + 3 : ℤ) = 0 := by
      exact_mod_cast (by nlinarith [hre, Real.pi_pos] : (4 * (m : ℝ) + 3) = 0)
    omega
  · intro h
    obtain ⟨m, n, hmn⟩ := (t4_zero_iff _).mp h
    have hre := congrArg Complex.re hmn
    have him := congrArg Complex.im hmn
    have hw_eq : w / 2 = ((n : ℝ) + 1 / 2) * (Real.pi * imTau) := by
      simp [tau0, mul_im, add_im, mul_re, add_re, div_ofNat_im] at him; linarith
    have hn0 : -(1 / 2 : ℝ) < (n : ℝ) := by nlinarith [hw0, hw_eq, hp]
    have hn1 : (n : ℝ) < 1 / 2 := by dsimp [wmax] at hw1; nlinarith [hw1, hw_eq, hp]
    have hn : n = 0 := by
      have : -1 < n ∧ n < 1 := ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < n), by exact_mod_cast (by linarith : (n : ℝ) < 1)⟩
      omega
    subst hn
    simp [tau0, mul_re, add_re, mul_im, add_im] at hre
    have : (4 * m + 1 : ℤ) = 0 := by
      exact_mod_cast (by nlinarith [hre, Real.pi_pos] : (4 * (m : ℝ) + 1) = 0)
    omega

lemma deriv_sC {z : ℂ} (hz : t2 z ≠ 0) :
    deriv sC z = -2 * (t2 om ^ 2 * deriv t1 0 / (t2 0 * t3 0 * t4 0)) *
      (t1 z * t3 z * t4 z) / t2 z ^ 3 := by
  have hev : sC =ᶠ[𝓝 z] fun w => r1C - (t2 om / t2 0) ^ 2 * (t1 w / t2 w) ^ 2 := by
    have hopen : IsOpen {w : ℂ | t2 w ≠ 0} := isOpen_ne.preimage differentiable_t2.continuous
    filter_upwards [hopen.mem_nhds hz] with w hw
    linear_combination sC_sub_r1C hw
  have hdiv : HasDerivAt (fun w => t1 w / t2 w)
      ((deriv t1 z * t2 z - t1 z * deriv t2 z) / t2 z ^ 2) z :=
    (differentiable_t1 z).hasDerivAt.div (differentiable_t2 z).hasDerivAt hz
  have hd : HasDerivAt (fun w => r1C - (t2 om / t2 0) ^ 2 * (t1 w / t2 w) ^ 2)
      (-((t2 om / t2 0) ^ 2 * (2 * (t1 z / t2 z) * ((deriv t1 z * t2 z - t1 z * deriv t2 z) / t2 z ^ 2)))) z :=
    ((hasDerivAt_const z r1C).sub ((hdiv.pow 2).const_mul ((t2 om / t2 0) ^ 2))).congr_deriv (by ring)
  rw [hev.deriv_eq, hd.deriv, wronskian_t1_t2 z]
  field_simp [hz, t2_zero_ne, t3_zero_ne, t4_zero_ne]

lemma sC_ode {z : ℂ} (hz : t2 z ≠ 0) :
    -(deriv sC z) ^ 2 / 4 = Q3C (sC z) := by
  rw [deriv_sC hz, Q3C, sC_sub_r1C hz, sC_sub_r2C hz, sC_sub_r3C hz]
  have hU : (U1p_om : ℂ) = deriv t1 0 ^ 2 / (2 * t2 om ^ 2) := by
    have hd1 : deriv t1 0 = (t1Rd 0 : ℂ) := by simpa using deriv_t1_ofReal 0
    rw [hd1, t2_ofReal]; dsimp [U1p_om]; push_cast; rfl
  rw [hU]
  field_simp [hz, t2_zero_ne, t3_zero_ne, t4_zero_ne, t2_om_ne]
  ring

def Q3 (s : ℝ) : ℝ := 2 * U1p_om * (s - s0) * ((s - r2C.re) ^ 2 + r2C.im ^ 2)

lemma r1C_eq_s0 : r1C = (s0 : ℂ) := by
  have ht20 : t2 0 = (t2R 0 : ℂ) := by simpa using t2_ofReal 0
  simp only [r1C, s0, t1_ofReal, ht20]; push_cast; rfl

lemma Q3C_ofReal (s : ℝ) : Q3C (s : ℂ) = (Q3 s : ℂ) := by
  have hprod : ((s : ℂ) - r2C) * ((s : ℂ) - r3C) = (((s - r2C.re) ^ 2 + r2C.im ^ 2 : ℝ) : ℂ) := by
    have hc : (s : ℂ) - r3C = starRingEnd ℂ ((s : ℂ) - r2C) := by
      simp [map_sub, conj_ofReal, conj_r2C]
    rw [hc, mul_conj, Complex.normSq_apply]
    push_cast; simp; ring
  calc Q3C (s : ℂ)
      = 2 * (U1p_om : ℂ) * ((s : ℂ) - (s0 : ℂ)) * (((s : ℂ) - r2C) * ((s : ℂ) - r3C)) := by
          rw [Q3C, r1C_eq_s0]; ring
    _ = (Q3 s : ℂ) := by rw [hprod]; simp only [Q3]; push_cast; ring

lemma sFn_gt_s0 {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) : s0 < sFn w := by
  have ⟨ht1, ht2, _, _⟩ := t1_t2_t3_t4_half_iw_ne hw0 hw1
  have h1 := sC_sub_r1C ht2
  rw [sC_half_iw_eq w, r1C_eq_s0] at h1
  have ht1_im : starRingEnd ℂ (t1 ((w : ℂ) * I / 2)) = -t1 ((w : ℂ) * I / 2) := by
    rw [conj_t1, conj_half_iw, t1_neg]
  have ht2_re : starRingEnd ℂ (t2 ((w : ℂ) * I / 2)) = t2 ((w : ℂ) * I / 2) := by
    rw [conj_t2, conj_half_iw, t2_neg]
  have hneg_sq : -(t1 ((w : ℂ) * I / 2) / t2 ((w : ℂ) * I / 2)) ^ 2 =
      ((‖t1 ((w : ℂ) * I / 2) / t2 ((w : ℂ) * I / 2)‖ ^ 2 : ℝ) : ℂ) := by
    set q : ℂ := t1 ((w : ℂ) * I / 2) / t2 ((w : ℂ) * I / 2)
    have hq_im : starRingEnd ℂ q = -q := by simp only [q, map_div₀, ht1_im, ht2_re, neg_div]
    have hm := mul_conj q
    rw [hq_im, Complex.normSq_eq_norm_sq] at hm
    calc -q ^ 2 = q * -q := by ring
      _ = ((‖q‖ ^ 2 : ℝ) : ℂ) := hm
  have hr : ((sFn w - s0 : ℝ) : ℂ) = (((t2R om / t2R 0) ^ 2 *
      ‖t1 ((w : ℂ) * I / 2) / t2 ((w : ℂ) * I / 2)‖ ^ 2 : ℝ) : ℂ) := by
    have ht20 : t2 0 = (t2R 0 : ℂ) := by simpa using t2_ofReal 0
    have hc : (t2 om / t2 0) ^ 2 = (((t2R om / t2R 0) ^ 2 : ℝ) : ℂ) := by
      rw [t2_ofReal, ht20]; push_cast; rfl
    rw [show ((sFn w - s0 : ℝ) : ℂ) = (sFn w : ℂ) - (s0 : ℂ) by push_cast; rfl, h1,
      show -(t2 om / t2 0) ^ 2 * (t1 ((w : ℂ) * I / 2) / t2 ((w : ℂ) * I / 2)) ^ 2 =
        (t2 om / t2 0) ^ 2 * (-(t1 ((w : ℂ) * I / 2) / t2 ((w : ℂ) * I / 2)) ^ 2) by ring,
      hc, hneg_sq]
    push_cast; rfl
  have hr' : sFn w - s0 = (t2R om / t2R 0) ^ 2 * ‖t1 ((w : ℂ) * I / 2) / t2 ((w : ℂ) * I / 2)‖ ^ 2 := by
    exact_mod_cast hr
  have hpos : 0 < (t2R om / t2R 0) ^ 2 * ‖t1 ((w : ℂ) * I / 2) / t2 ((w : ℂ) * I / 2)‖ ^ 2 :=
    mul_pos (sq_pos_of_pos (div_pos t2R_om_pos t2R_zero_pos))
      (sq_pos_of_pos (norm_pos_iff.mpr (div_ne_zero ht1 ht2)))
  linarith

lemma hasDerivAt_sFn_complex {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) :
    HasDerivAt (fun t : ℝ => sC ((t : ℂ) * I / 2)) (deriv sC ((w : ℂ) * I / 2) * (I / 2)) w := by
  have ⟨_, ht2, _, _⟩ := t1_t2_t3_t4_half_iw_ne hw0 hw1
  have hsC_d : DifferentiableAt ℂ sC ((w : ℂ) * I / 2) :=
    (((differentiable_t1.comp (differentiable_id.sub_const _)).neg.mul
      (differentiable_t1.comp (differentiable_id.add_const _))) ((w : ℂ) * I / 2)).div
      ((differentiable_t2.pow 2) ((w : ℂ) * I / 2)) (pow_ne_zero 2 ht2)
  have hz : HasDerivAt (fun t : ℝ => (t : ℂ) * I / 2) (I / 2 : ℂ) w :=
    (((hasDerivAt_id w).ofReal_comp.mul_const I).div_const 2).congr_deriv (by simp)
  have hcomp0 := (hsC_d.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt w hz
  change HasDerivAt (fun t : ℝ => sC ((t : ℂ) * I / 2))
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv sC ((w : ℂ) * I / 2))) (I / 2)) w at hcomp0
  have hd_eq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv sC ((w : ℂ) * I / 2))) (I / 2) =
      deriv sC ((w : ℂ) * I / 2) * (I / 2) := by simp [mul_comm]
  exact hd_eq ▸ hcomp0

lemma hasDerivAt_sFn {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) :
    HasDerivAt sFn ((deriv sC ((w : ℂ) * I / 2) * (I / 2)).re) w := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt w (hasDerivAt_sFn_complex hw0 hw1)
  change HasDerivAt sFn ((deriv sC ((w : ℂ) * I / 2) * (I / 2)).re) w at h
  exact h

lemma sFn_deriv_complex {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) :
    ((deriv sFn w : ℝ) : ℂ) = deriv sC ((w : ℂ) * I / 2) * (I / 2) := by
  have h1 := hasDerivAt_sFn_complex hw0 hw1
  have h2 := (hasDerivAt_sFn hw0 hw1).ofReal_comp
  have heq : (fun t : ℝ => sC ((t : ℂ) * I / 2)) = fun t : ℝ => ((sFn t : ℝ) : ℂ) :=
    funext sC_half_iw_eq
  rw [heq] at h1
  rw [(hasDerivAt_sFn hw0 hw1).deriv]
  exact h2.unique h1

lemma sFn_ode {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) :
    deriv sFn w ^ 2 = Q3 (sFn w) := by
  have ⟨_, ht2, _, _⟩ := t1_t2_t3_t4_half_iw_ne hw0 hw1
  have h1 : ((deriv sFn w : ℝ) : ℂ) ^ 2 = -(deriv sC ((w : ℂ) * I / 2)) ^ 2 / 4 := by
    rw [sFn_deriv_complex hw0 hw1, mul_pow, div_pow, I_sq]; ring
  rw [sC_ode ht2, sC_half_iw_eq w, Q3C_ofReal] at h1
  exact_mod_cast h1

lemma deriv_sFn_ne {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) : deriv sFn w ≠ 0 := by
  have ⟨ht1, ht2, ht3, ht4⟩ := t1_t2_t3_t4_half_iw_ne hw0 hw1
  intro hd
  have hc := sFn_deriv_complex hw0 hw1
  rw [hd, Complex.ofReal_zero] at hc
  have hd0 : deriv sC ((w : ℂ) * I / 2) = 0 :=
    (mul_eq_zero.mp hc.symm).resolve_right (div_ne_zero I_ne_zero two_ne_zero)
  rw [deriv_sC ht2] at hd0
  have hnum_ne : -2 * (t2 om ^ 2 * deriv t1 0 / (t2 0 * t3 0 * t4 0)) *
      (t1 ((w : ℂ) * I / 2) * t3 ((w : ℂ) * I / 2) * t4 ((w : ℂ) * I / 2)) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (by norm_num) (div_ne_zero (mul_ne_zero (pow_ne_zero 2 t2_om_ne) deriv_t1_zero_ne)
        (mul_ne_zero (mul_ne_zero t2_zero_ne t3_zero_ne) t4_zero_ne)))
      (mul_ne_zero (mul_ne_zero ht1 ht3) ht4)
  exact hnum_ne ((div_eq_zero_iff.mp hd0).resolve_right (pow_ne_zero 3 ht2))

lemma wmax_half_I_eq : (wmax : ℂ) * I / 2 = Real.pi * tau0 - Real.pi / 2 := by
  dsimp [wmax, tau0]; push_cast; ring_nf

lemma tendsto_sFn_top : Tendsto sFn (𝓝[<] wmax) atTop := by
  have hnum_lim : Tendsto (fun w : ℝ => -t1 ((w : ℂ) * I / 2 - om) * t1 ((w : ℂ) * I / 2 + om))
      (𝓝[<] wmax) (𝓝 (-(q0⁻¹ ^ 2 * t2 om ^ 2))) := by
    have hcont : Continuous (fun w : ℝ => -t1 ((w : ℂ) * I / 2 - om) * t1 ((w : ℂ) * I / 2 + om)) :=
      ((differentiable_t1.continuous.comp ((continuous_ofReal.mul continuous_const).div_const 2 |>.sub continuous_const)).neg).mul
        (differentiable_t1.continuous.comp ((continuous_ofReal.mul continuous_const).div_const 2 |>.add continuous_const))
    have hval : -t1 ((wmax : ℂ) * I / 2 - om) * t1 ((wmax : ℂ) * I / 2 + om) = -(q0⁻¹ ^ 2 * t2 om ^ 2) := by
      rw [wmax_half_I_eq,
        show Real.pi * tau0 - Real.pi / 2 - (om : ℂ) = ((-(om : ℂ) + Real.pi * tau0) - Real.pi / 2) by ring,
        show Real.pi * tau0 - Real.pi / 2 + (om : ℂ) = (((om : ℂ) + Real.pi * tau0) - Real.pi / 2) by ring]
      have hsh (z : ℂ) : t1 (z - Real.pi / 2) = -t2 z := by
        have h' := t2_add_pi_div_two (z - Real.pi / 2)
        rw [sub_add_cancel] at h'
        linear_combination h'
      rw [hsh, hsh, t2_add_pi_tau, t2_add_pi_tau, t2_neg]
      have he : exp (2 * (om : ℂ) * I) * exp (-2 * (om : ℂ) * I) = 1 := by
        rw [← exp_add]; simp
      rw [show -2 * (-(om : ℂ)) * I = 2 * (om : ℂ) * I by ring]
      have hmul : q0⁻¹ * exp (2 * (om : ℂ) * I) * t2 om * (q0⁻¹ * exp (-2 * (om : ℂ) * I) * t2 om) = q0⁻¹ ^ 2 * t2 om ^ 2 := by
        linear_combination q0⁻¹ ^ 2 * t2 om ^ 2 * he
      linear_combination -hmul
    exact hval ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hden_lim : Tendsto (fun w : ℝ => ‖t2 ((w : ℂ) * I / 2)‖ ^ 2) (𝓝[<] wmax) (𝓝[>] 0) := by
    have hcont : Continuous (fun w : ℝ => ‖t2 ((w : ℂ) * I / 2)‖ ^ 2) :=
      (differentiable_t2.continuous.comp ((continuous_ofReal.mul continuous_const).div_const 2)).norm.pow 2
    have h0 : ‖t2 ((wmax : ℂ) * I / 2)‖ ^ 2 = 0 := by
      rw [wmax_half_I_eq, (t2_zero_iff _).mpr ⟨-1, 1, by push_cast; ring⟩]; simp
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT wmax_pos] with w hw
    exact sq_pos_of_pos (norm_pos_iff.mpr (t2_half_iw_ne hw.1 hw.2))
  have hnorm_lim : Tendsto (fun w : ℝ => ‖sC ((w : ℂ) * I / 2)‖) (𝓝[<] wmax) atTop := by
    have hc_pos : 0 < ‖-(q0⁻¹ ^ 2 * t2 om ^ 2)‖ :=
      norm_pos_iff.mpr (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero q0_ne_zero)) (pow_ne_zero 2 t2_om_ne)))
    have hprod := (hnum_lim.norm).pos_mul_atTop hc_pos (tendsto_inv_nhdsGT_zero.comp hden_lim)
    refine hprod.congr fun w => ?_
    dsimp [sC]; simp [norm_pow, div_eq_mul_inv]
  refine hnorm_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT wmax_pos] with w hw
  rw [sC_half_iw_eq w, Complex.norm_real, Real.norm_of_nonneg (by linarith [s0_pos, sFn_gt_s0 hw.1 hw.2])]

lemma Q3_pos_of_gt {s : ℝ} (hs : s0 < s) : 0 < Q3 s := by
  have hsFn0 : sFn 0 = s0 := by
    have ht20 : t2 0 = (t2R 0 : ℂ) := by simpa using t2_ofReal 0
    simp only [sFn, sC, Complex.ofReal_zero, zero_mul, zero_div, zero_sub, zero_add, t1_neg,
      t1_ofReal, ht20, s0]
    have hc : -( -(t1R om : ℂ)) * (t1R om : ℂ) / (t2R 0 : ℂ) ^ 2 = (((t1R om / t2R 0) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, Complex.ofReal_re]
  obtain ⟨w1, hw1_lt, hw1_gt⟩ : ∃ w1 ∈ Ioo 0 wmax, s < sFn w1 := by
    have hev := (tendsto_sFn_top.eventually_gt_atTop s).and (Ioo_mem_nhdsLT wmax_pos)
    obtain ⟨w1, hgt, hmem⟩ := hev.exists
    exact ⟨w1, hmem, hgt⟩
  have hcont_sub : ContinuousOn sFn (Icc 0 w1) := fun w hw => by
    have ht2 : t2 ((w : ℂ) * I / 2) ≠ 0 := by
      rcases eq_or_lt_of_le hw.1 with rfl | hpos
      · simpa using t2_zero_ne
      · exact t2_half_iw_ne hpos (lt_of_le_of_lt hw.2 hw1_lt.2)
    have hcs : ContinuousAt (fun t : ℝ => sC ((t : ℂ) * I / 2)) w :=
      (((differentiable_t1.continuous.comp ((continuous_ofReal.mul continuous_const).div_const 2 |>.sub continuous_const)).neg.mul
        (differentiable_t1.continuous.comp ((continuous_ofReal.mul continuous_const).div_const 2 |>.add continuous_const))).continuousAt).div
        (((differentiable_t2.continuous.comp ((continuous_ofReal.mul continuous_const).div_const 2)).pow 2).continuousAt)
        (pow_ne_zero 2 ht2)
    exact (Complex.continuous_re.continuousAt.comp hcs).continuousWithinAt
  obtain ⟨w, hw_mem, hsw⟩ := intermediate_value_Icc hw1_lt.1.le hcont_sub ⟨by linarith [hsFn0], hw1_gt.le⟩
  have hw0 : 0 < w := lt_of_le_of_ne hw_mem.1 (by rintro rfl; linarith [hsFn0, hsw])
  have hw1 : w < wmax := lt_of_le_of_lt hw_mem.2 hw1_lt.2
  rw [← hsw, ← sFn_ode hw0 hw1]
  exact sq_pos_of_ne_zero (deriv_sFn_ne hw0 hw1)

lemma deriv_sFn_pos {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) : 0 < deriv sFn w := by
  have hne := deriv_sFn_ne hw0 hw1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exfalso
    have hs_cont : ContinuousOn (deriv sFn) (Ioo 0 wmax) := by
      intro t ht
      have ⟨_, ht2, _, _⟩ := t1_t2_t3_t4_half_iw_ne ht.1 ht.2
      have hderiv_eq : EqOn (deriv sFn) (fun x => (deriv sC ((x : ℂ) * I / 2) * (I / 2)).re) (Ioo 0 wmax) :=
        fun x hx => (hasDerivAt_sFn hx.1 hx.2).deriv
      have hd_cont : ContinuousAt (fun x : ℝ => (deriv sC ((x : ℂ) * I / 2) * (I / 2)).re) t := by
        have hcs : ContinuousAt (fun x : ℝ => (-2 * (t2 om ^ 2 * deriv t1 0 / (t2 0 * t3 0 * t4 0)) *
            (t1 ((x : ℂ) * I / 2) * t3 ((x : ℂ) * I / 2) * t4 ((x : ℂ) * I / 2)) / t2 ((x : ℂ) * I / 2) ^ 3 * (I / 2)).re) t :=
          Complex.continuous_re.continuousAt.comp ((((continuous_const.mul
            (((differentiable_t1.continuous.comp ((continuous_ofReal.mul continuous_const).div_const 2)).mul
              (differentiable_t3.continuous.comp ((continuous_ofReal.mul continuous_const).div_const 2))).mul
              (differentiable_t4.continuous.comp ((continuous_ofReal.mul continuous_const).div_const 2)))).continuousAt).div
            (((differentiable_t2.continuous.comp ((continuous_ofReal.mul continuous_const).div_const 2)).pow 3).continuousAt)
            (pow_ne_zero 3 ht2)).mul continuousAt_const)
        refine hcs.congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun x hx => ?_)
        dsimp only
        rw [deriv_sC (t1_t2_t3_t4_half_iw_ne hx.1 hx.2).2.1]
      exact (hd_cont.congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun x hx => (hderiv_eq hx).symm)).continuousWithinAt
    have hneg_all : ∀ t ∈ Ioo 0 wmax, deriv sFn t < 0 := by
      intro t ht
      by_contra hge; push Not at hge
      have hpos : 0 < deriv sFn t := lt_of_le_of_ne hge (Ne.symm (deriv_sFn_ne ht.1 ht.2))
      have hsub : uIcc w t ⊆ Ioo 0 wmax := ordConnected_Ioo.uIcc_subset ⟨hw0, hw1⟩ ht
      have h0 : (0 : ℝ) ∈ deriv sFn '' uIcc w t :=
        intermediate_value_uIcc (hs_cont.mono hsub) (by
          rw [mem_uIcc]; exact Or.inl ⟨hlt.le, hpos.le⟩)
      obtain ⟨u, hu, hu0⟩ := h0
      exact deriv_sFn_ne (hsub hu).1 (hsub hu).2 hu0
    have hanti : AntitoneOn sFn (Ioo 0 wmax) :=
      antitoneOn_of_deriv_nonpos (convex_Ioo 0 wmax)
        (fun t ht => (hasDerivAt_sFn ht.1 ht.2).continuousAt.continuousWithinAt)
        (fun t ht => (hasDerivAt_sFn (interior_subset ht).1 (interior_subset ht).2).differentiableAt.differentiableWithinAt)
        (fun t ht => (hneg_all t (interior_subset ht)).le)
    obtain ⟨w3, hgt3, hw3⟩ := ((tendsto_sFn_top.eventually_gt_atTop (sFn w)).and (Ioo_mem_nhdsLT hw1)).exists
    have hle := hanti ⟨hw0, hw1⟩ ⟨lt_trans hw0 hw3.1, hw3.2⟩ hw3.1.le
    linarith
  · exact hgt

lemma Q3_deriv_s0_pos : 0 < deriv Q3 s0 := by
  have hd : HasDerivAt Q3 (2 * U1p_om * ((s0 - r2C.re) ^ 2 + r2C.im ^ 2)) s0 := by
    have h1 : HasDerivAt (fun s : ℝ => 2 * U1p_om * (s - s0)) (2 * U1p_om) s0 :=
      (((hasDerivAt_id s0).sub_const s0).const_mul (2 * U1p_om)).congr_deriv (by ring)
    have h2 : DifferentiableAt ℝ (fun s : ℝ => (s - r2C.re) ^ 2 + r2C.im ^ 2) s0 := by fun_prop
    exact (h1.mul h2.hasDerivAt).congr_deriv (by ring)
  rw [hd.deriv]
  have hne : (s0 : ℂ) ≠ r2C := by
    intro h
    have hs0_eq : sC 0 = r1C := by
      simp only [sC, zero_sub, zero_add, t1_neg, r1C, t1_ofReal]; ring
    have hsub := sC_sub_r2C t2_zero_ne
    rw [hs0_eq, r1C_eq_s0, h, sub_self] at hsub
    have hfac_ne : -(t2 om / t4 0) ^ 2 ≠ 0 :=
      neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero t2_om_ne t4_zero_ne))
    have hsq := (mul_eq_zero.mp hsub.symm).resolve_left hfac_ne
    exact t3_zero_ne (div_eq_zero_iff.mp (eq_zero_of_pow_eq_zero hsq) |>.resolve_right t2_zero_ne)
  have hpos : 0 < (s0 - r2C.re) ^ 2 + r2C.im ^ 2 := by
    by_contra hle; push Not at hle
    have hre : s0 - r2C.re = 0 := by nlinarith [sq_nonneg (s0 - r2C.re), sq_nonneg r2C.im]
    have him : r2C.im = 0 := by nlinarith [sq_nonneg (s0 - r2C.re), sq_nonneg r2C.im]
    exact hne (Complex.ext (by simp only [Complex.ofReal_re]; linarith) (by simp only [Complex.ofReal_im]; linarith))
  exact mul_pos (mul_pos two_pos U1p_om_pos) hpos

def t1Rdd (x : ℝ) : ℝ :=
  2 * q0Quart.re * ∑' k : ℕ, (-1 : ℝ) ^ k * (-1 : ℝ) ^ tri k * r0 ^ (2 * tri k) *
    -((2 * (k : ℝ) + 1) ^ 2 * Real.sin ((2 * (k : ℝ) + 1) * x))

lemma q0Quart_re_pos : 0 < q0Quart.re := by
  simp only [q0Quart, Complex.ofReal_re]; exact Real.exp_pos _

lemma hasDerivAt_t1Rd (x : ℝ) : HasDerivAt t1Rd (t1Rdd x) x := by
  have h := hasDerivAt_real_trig_series (p := 2)
    (f := fun k y => (-1 : ℝ) ^ k * (-1 : ℝ) ^ tri (k : ℤ) * r0 ^ (2 * tri (k : ℤ)) *
      ((2 * (k : ℝ) + 1) * Real.cos ((2 * (k : ℝ) + 1) * y)))
    (g := fun k y => (-1 : ℝ) ^ k * (-1 : ℝ) ^ tri (k : ℤ) * r0 ^ (2 * tri (k : ℤ)) *
      -((2 * (k : ℝ) + 1) ^ 2 * Real.sin ((2 * (k : ℝ) + 1) * y)))
    (fun k y => by
      have hc := (Real.hasDerivAt_cos ((2 * (k : ℝ) + 1) * y)).comp y
        ((hasDerivAt_id y).const_mul (2 * (k : ℝ) + 1))
      exact ((hc.const_mul (2 * (k : ℝ) + 1)).const_mul _).congr_deriv (by ring))
    (fun k y => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
        abs_neg, abs_one, one_pow, one_pow, one_mul, one_mul,
        abs_of_nonneg (pow_nonneg r0_pos.le _), abs_neg, abs_mul,
        abs_of_nonneg (sq_nonneg _)]
      calc r0 ^ (2 * tri (k : ℤ)) * ((2 * (k : ℝ) + 1) ^ 2 * |Real.sin ((2 * (k : ℝ) + 1) * y)|)
          ≤ r0 ^ (2 * tri (k : ℤ)) * ((2 * (k : ℝ) + 1) ^ 2 * 1) := by
            have := Real.abs_sin_le_one ((2 * (k : ℝ) + 1) * y); gcongr; exact pow_nonneg r0_pos.le _
        _ = (2 * (k : ℝ) + 1) ^ 2 * r0 ^ (2 * tri (k : ℤ)) := by ring)
    ((summable_tail_poly 2).of_norm_bounded fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
        abs_neg, abs_one, one_pow, one_pow, one_mul, one_mul,
        abs_of_nonneg (pow_nonneg r0_pos.le _), abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2 * (k : ℝ) + 1)]
      have h1 : (2 * (k : ℝ) + 1) ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
      calc r0 ^ (2 * tri (k : ℤ)) * ((2 * (k : ℝ) + 1) * |Real.cos ((2 * (k : ℝ) + 1) * 0)|)
          ≤ r0 ^ (2 * tri (k : ℤ)) * ((2 * (k : ℝ) + 1) * 1) := by
            have := Real.abs_cos_le_one ((2 * (k : ℝ) + 1) * 0); gcongr; exact pow_nonneg r0_pos.le _
        _ ≤ (2 * (k : ℝ) + 1) ^ 2 * r0 ^ (2 * tri (k : ℤ)) := by nlinarith [pow_nonneg r0_pos.le (2 * tri (k : ℤ))])
    x
  have hc := h.const_mul (2 * q0Quart.re)
  have h1 : (fun y => 2 * q0Quart.re * ∑' k : ℕ, (-1 : ℝ) ^ k * (-1 : ℝ) ^ tri (k : ℤ) * r0 ^ (2 * tri (k : ℤ)) * ((2 * (k : ℝ) + 1) * Real.cos ((2 * (k : ℝ) + 1) * y))) = t1Rd := by
    funext y; dsimp only [t1Rd, q0Quart, Complex.ofReal_re]; congr 1; apply tsum_congr; intro k; rw [pow_add]; ring
  have h2 : 2 * q0Quart.re * ∑' k : ℕ, (-1 : ℝ) ^ k * (-1 : ℝ) ^ tri (k : ℤ) * r0 ^ (2 * tri (k : ℤ)) * -((2 * (k : ℝ) + 1) ^ 2 * Real.sin ((2 * (k : ℝ) + 1) * x)) = t1Rdd x := by simp [t1Rdd]
  rwa [h1, h2] at hc

lemma deriv2_t1_ofReal (x : ℝ) : deriv (deriv t1) x = (t1Rdd x : ℂ) := by
  have hd : HasDerivAt (fun t : ℝ => deriv t1 t) (t1Rdd x : ℂ) x := by
    have heq : (fun t : ℝ => deriv t1 t) = fun t : ℝ => (t1Rd t : ℂ) := funext deriv_t1_ofReal
    rw [heq]; exact (hasDerivAt_t1Rd x).ofReal_comp
  have hc := ((differentiable_deriv_c differentiable_t1) x).hasDerivAt.comp_ofReal
  exact hc.unique hd

lemma t2Rdd_zero_pos : 0 < t2Rdd 0 := by
  dsimp [t2Rdd]
  refine mul_pos (mul_pos two_pos q0Quart_re_pos) ?_
  let f : ℕ → ℝ := fun k => (-1 : ℝ) ^ (tri (k : ℤ) + 1) * r0 ^ (2 * tri (k : ℤ)) *
    (2 * (k : ℝ) + 1) ^ 2 * Real.cos ((2 * (k : ℝ) + 1) * 0)
  have hf_bd (k : ℕ) : |f k| ≤ (2 * (k : ℝ) + 1) ^ 2 * r0 ^ (2 * tri (k : ℤ)) := by
    dsimp [f]
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg r0_pos.le _), abs_of_nonneg (sq_nonneg _),
      mul_zero, Real.cos_zero, abs_one, mul_one, mul_comm]
  have hf_sum : Summable f := (summable_tail_poly 2).of_norm_bounded fun k => by simpa [Real.norm_eq_abs] using hf_bd k
  change 0 < ∑' k : ℕ, f k
  rw [tsum_split_two hf_sum]
  have h0 : f 0 = -1 := by dsimp [f]; rw [show tri (0 : ℤ) = 0 by decide]; norm_num
  have h1 : f 1 = 9 * r0 ^ 2 := by dsimp [f]; rw [show tri (1 : ℤ) = 1 by decide]; simp; ring
  have htail : |∑' k : ℕ, f (k + 2)| ≤ 0.075 :=
    norm_tail_le (fun k => hf_bd (k + 2)) tail_bound_d2
  have hr2 : (0.133 : ℝ) < r0 ^ 2 := by nlinarith [r0_gt_365]
  linarith [(abs_le.mp htail).1]

lemma t1Rdd_om_neg : t1Rdd om < 0 := by
  dsimp [t1Rdd]
  refine mul_neg_of_pos_of_neg (mul_pos two_pos q0Quart_re_pos) ?_
  let f : ℕ → ℝ := fun k => (-1 : ℝ) ^ k * (-1 : ℝ) ^ tri (k : ℤ) * r0 ^ (2 * tri (k : ℤ)) *
    -((2 * (k : ℝ) + 1) ^ 2 * Real.sin ((2 * (k : ℝ) + 1) * om))
  have hf_bd (k : ℕ) : |f k| ≤ (2 * (k : ℝ) + 1) ^ 2 * r0 ^ (2 * tri (k : ℤ)) := by
    dsimp [f]
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_neg, abs_one, one_pow, one_pow, one_mul, one_mul,
      abs_of_nonneg (pow_nonneg r0_pos.le _), abs_neg, abs_mul,
      abs_of_nonneg (sq_nonneg _)]
    calc r0 ^ (2 * tri (k : ℤ)) * ((2 * (k : ℝ) + 1) ^ 2 * |Real.sin ((2 * (k : ℝ) + 1) * om)|)
        ≤ r0 ^ (2 * tri (k : ℤ)) * ((2 * (k : ℝ) + 1) ^ 2 * 1) := by
          have := Real.abs_sin_le_one ((2 * (k : ℝ) + 1) * om); gcongr; exact pow_nonneg r0_pos.le _
      _ = (2 * (k : ℝ) + 1) ^ 2 * r0 ^ (2 * tri (k : ℤ)) := by ring
  have hf_sum : Summable f := (summable_tail_poly 2).of_norm_bounded fun k => by simpa [Real.norm_eq_abs] using hf_bd k
  change ∑' k : ℕ, f k < 0
  rw [tsum_split_two hf_sum]
  have h0 : f 0 = -Real.sin om := by dsimp [f]; rw [show tri (0 : ℤ) = 0 by decide]; simp
  have h1 : f 1 = -9 * r0 ^ 2 * Real.sin (3 * om) := by
    dsimp [f]; rw [show tri (1 : ℤ) = 1 by decide]; ring
  have hs_om : (0.29 : ℝ) ≤ Real.sin om := by
    have h2 : Real.sin 0.3 ≤ Real.sin om :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_d4]) (by linarith [om_lt, Real.pi_gt_d4]) om_gt.le
    have h3 := sin_ge_sub_cube_div_six (by norm_num : (0 : ℝ) ≤ 0.3)
    linarith
  have hs_3om : 0 ≤ Real.sin (3 * om) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [om_gt]) (by linarith [om_lt, Real.pi_gt_d4])
  have htail : |∑' k : ℕ, f (k + 2)| ≤ 0.075 :=
    norm_tail_le (fun k => hf_bd (k + 2)) tail_bound_d2
  have h1_le : f 1 ≤ 0 := by rw [h1]; nlinarith [sq_nonneg r0, hs_3om]
  linarith [(abs_le.mp htail).2]

def H_val (u w : ℝ) : ℝ := Real.log ((‖gam u w‖ ^ 2 + 1) / eh u w)

lemma gam_norm_om {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) : ‖gam om w‖ = R_om := by
  have hg : gam om w ≠ 0 := by
    dsimp [gam]
    have h1 : t1 (((om : ℂ) + (w : ℂ) * I - 3 * (om : ℂ)) / 2) ≠ 0 := by
      convert t1_half_ne om hw0 hw1 (-3 * om) using 2; push_cast; ring
    have h2 : t1 (((om : ℂ) + (w : ℂ) * I + (om : ℂ)) / 2) ≠ 0 := t1_half_ne om hw0 hw1 om
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (by exact_mod_cast R_om_pos.ne')) h1) h2
  have h := gam_inv_sym om w
  rw [show 2 * om - om = om by ring] at h
  have hmul : gam om w * starRingEnd ℂ (gam om w) = ((R_om ^ 2 : ℝ) : ℂ) := by
    conv_lhs => arg 1; rw [h]
    rw [div_mul_cancel₀ _ ((map_ne_zero (starRingEnd ℂ)).mpr hg)]; push_cast; rfl
  have hc := mul_conj (gam om w)
  rw [Complex.normSq_eq_norm_sq] at hc
  have hsq : ‖gam om w‖ ^ 2 = R_om ^ 2 := by exact_mod_cast hc.symm.trans hmul
  nlinarith [norm_nonneg (gam om w), R_om_pos]

lemma gam_norm_pi_om {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) : ‖gam (Real.pi + om) w‖ = R_om := by
  have hg : gam (Real.pi + om) w ≠ 0 := by
    dsimp [gam]
    have h1 : t1 ((((Real.pi + om : ℝ) : ℂ) + (w : ℂ) * I - 3 * (om : ℂ)) / 2) ≠ 0 := by
      convert t1_half_ne (Real.pi + om) hw0 hw1 (-3 * om) using 2; push_cast; ring
    have h2 : t1 ((((Real.pi + om : ℝ) : ℂ) + (w : ℂ) * I + (om : ℂ)) / 2) ≠ 0 :=
      t1_half_ne (Real.pi + om) hw0 hw1 om
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (by exact_mod_cast R_om_pos.ne')) h1) h2
  have h := gam_inv_sym (Real.pi + om) w
  rw [show 2 * om - (Real.pi + om) = om - Real.pi by ring] at h
  have hper : gam (om - Real.pi) w = gam (Real.pi + om) w := by
    have := gam_add_two_pi (om - Real.pi) w
    rw [show om - Real.pi + 2 * Real.pi = Real.pi + om by ring] at this
    exact this.symm
  rw [hper] at h
  have hmul : gam (Real.pi + om) w * starRingEnd ℂ (gam (Real.pi + om) w) = ((R_om ^ 2 : ℝ) : ℂ) := by
    conv_lhs => arg 1; rw [h]
    rw [div_mul_cancel₀ _ ((map_ne_zero (starRingEnd ℂ)).mpr hg)]; push_cast; rfl
  have hc := mul_conj (gam (Real.pi + om) w)
  rw [Complex.normSq_eq_norm_sq] at hc
  have hsq : ‖gam (Real.pi + om) w‖ ^ 2 = R_om ^ 2 := by exact_mod_cast hc.symm.trans hmul
  nlinarith [norm_nonneg (gam (Real.pi + om) w), R_om_pos]

lemma hasDerivAt_log_norm_imag {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) (w : ℝ)
    (hfc : f (((w - wmax : ℝ) : ℂ) * I / 2 + c) ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log ‖f (((t - wmax : ℝ) : ℂ) * I / 2 + c)‖)
      (-(deriv f (((w - wmax : ℝ) : ℂ) * I / 2 + c) / f (((w - wmax : ℝ) : ℂ) * I / 2 + c)).im / 2) w := by
  set z : ℂ := ((w - wmax : ℝ) : ℂ) * I / 2 + c
  have hz : HasDerivAt (fun t : ℝ => ((t - wmax : ℝ) : ℂ) * I / 2) (I / 2 : ℂ) w :=
    (((hasDerivAt_id w).sub_const wmax).ofReal_comp.mul_const I).div_const 2 |>.congr_deriv (by norm_num)
  have hg_d := ((hasDerivAt_comp_add_c hf c (((w - wmax : ℝ) : ℂ) * I / 2)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt w hz
  change HasDerivAt (fun t : ℝ => f (((t - wmax : ℝ) : ℂ) * I / 2 + c))
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)) (I / 2)) w at hg_d
  have hhd : HasDerivAt (fun t : ℝ => f (((t - wmax : ℝ) : ℂ) * I / 2 + c)) (deriv f z * (I / 2)) w :=
    hg_d.congr_deriv (by simp [ContinuousLinearMap.smulRight_apply, mul_comm])
  have hcont_f : Continuous (fun t : ℝ => f (((t - wmax : ℝ) : ℂ) * I / 2 + c)) :=
    hf.continuous.comp (by fun_prop)
  have hopen : IsOpen {t : ℝ | f (((t - wmax : ℝ) : ℂ) * I / 2 + c) ≠ 0} :=
    isOpen_ne.preimage hcont_f
  have hlog_sq : ∀ᶠ t in 𝓝 w, Real.log ‖f (((t - wmax : ℝ) : ℂ) * I / 2 + c)‖ =
      Real.log (Complex.normSq (f (((t - wmax : ℝ) : ℂ) * I / 2 + c))) / 2 := by
    filter_upwards [hopen.mem_nhds hfc] with t _
    rw [Complex.normSq_eq_norm_sq, Real.log_pow]; simp
  have hnsq_d : HasDerivAt (fun t : ℝ => Complex.normSq (f (((t - wmax : ℝ) : ℂ) * I / 2 + c)))
      (2 * ((starRingEnd ℂ (f z) * deriv f z) * (I / 2)).re) w := by
    have hr_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt w hhd
    have hi_d := Complex.imCLM.hasFDerivAt.comp_hasDerivAt w hhd
    have hsum : HasDerivAt (fun t : ℝ => (f (((t - wmax : ℝ) : ℂ) * I / 2 + c)).re ^ 2 +
        (f (((t - wmax : ℝ) : ℂ) * I / 2 + c)).im ^ 2)
        (2 * (f z).re * (deriv f z * (I / 2)).re + 2 * (f z).im * (deriv f z * (I / 2)).im) w :=
      ((hr_d.pow 2).add (hi_d.pow 2)).congr_deriv (by simp [z])
    have hfn : (fun t : ℝ => (f (((t - wmax : ℝ) : ℂ) * I / 2 + c)).re ^ 2 +
        (f (((t - wmax : ℝ) : ℂ) * I / 2 + c)).im ^ 2) =
        fun t : ℝ => Complex.normSq (f (((t - wmax : ℝ) : ℂ) * I / 2 + c)) := by
      funext t; simp [Complex.normSq_apply, sq]
    rw [hfn] at hsum
    exact hsum.congr_deriv (by simp [Complex.mul_re, Complex.mul_im]; ring)
  have hdiv_d := (hnsq_d.log (Complex.normSq_pos.mpr hfc).ne').div_const 2
  refine (hdiv_d.congr_of_eventuallyEq hlog_sq).congr_deriv ?_
  have hdiv_eq : deriv f z / f z = (starRingEnd ℂ (f z) * deriv f z) / (Complex.normSq (f z) : ℂ) := by
    have hcm : starRingEnd ℂ (f z) * f z = (Complex.normSq (f z) : ℂ) := by
      rw [mul_comm, mul_conj]
    rw [← hcm, mul_div_mul_left _ _ ((map_ne_zero (starRingEnd ℂ)).mpr hfc)]
  rw [hdiv_eq, Complex.div_ofReal_im]
  have hre_eq : ((starRingEnd ℂ (f z) * deriv f z) * (I / 2)).re =
      -(starRingEnd ℂ (f z) * deriv f z).im / 2 := by
    simp [Complex.mul_re]; ring
  rw [hre_eq]; ring

private lemma eh_om_shift (w : ℝ) : eh om w =
    (‖t1 ((w - wmax : ℝ) * I / 2)‖ / ‖t2 ((w - wmax : ℝ) * I / 2 + om)‖) ^ 2 := by
  have harg1 : ((om : ℂ) + (w : ℂ) * I - om) / 2 = ((w - wmax : ℝ) * I / 2) + (Real.pi * tau0 - Real.pi / 2) := by
    rw [← wmax_half_I_eq]; push_cast; ring
  have harg2 : ((om : ℂ) + (w : ℂ) * I + om) / 2 = ((w - wmax : ℝ) * I / 2 + om) + (Real.pi * tau0 - Real.pi / 2) := by
    rw [← wmax_half_I_eq]; push_cast; ring
  have hsh2 (z : ℂ) : t2 (z + (Real.pi * tau0 - Real.pi / 2)) =
      q0⁻¹ * exp (-2 * (z - Real.pi / 2) * I) * t1 z := by
    rw [show z + (Real.pi * tau0 - Real.pi / 2) = (z - Real.pi / 2) + Real.pi * tau0 by ring,
      t2_add_pi_tau]
    have h' := t1_add_pi_div_two (z - Real.pi / 2)
    rw [sub_add_cancel] at h'
    rw [← h']
  have hsh1 (z : ℂ) : t1 (z + (Real.pi * tau0 - Real.pi / 2)) =
      q0⁻¹ * exp (-2 * (z - Real.pi / 2) * I) * t2 z := by
    rw [show z + (Real.pi * tau0 - Real.pi / 2) = (z - Real.pi / 2) + Real.pi * tau0 by ring,
      t1_add_pi_tau]
    have h' := t2_add_pi_div_two (z - Real.pi / 2)
    rw [sub_add_cancel] at h'
    rw [h']; ring
  dsimp [eh, gamU]
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow, norm_div, harg1, harg2, hsh2, hsh1]
  have hfac1 : ‖q0⁻¹ * exp (-2 * (((w - wmax : ℝ) * I / 2) - Real.pi / 2) * I)‖ = r0⁻¹ * Real.exp (w - wmax) := by
    rw [norm_mul, norm_inv, norm_q0, Complex.norm_exp]; congr 2; simp [mul_re, mul_im]; ring
  have hfac2 : ‖q0⁻¹ * exp (-2 * (((w - wmax : ℝ) * I / 2 + om) - Real.pi / 2) * I)‖ = r0⁻¹ * Real.exp (w - wmax) := by
    rw [norm_mul, norm_inv, norm_q0, Complex.norm_exp]; congr 2; simp [mul_re, mul_im]; ring
  have hpos : r0⁻¹ * Real.exp (w - wmax) ≠ 0 := (mul_pos (inv_pos.mpr r0_pos) (Real.exp_pos _)).ne'
  rw [norm_mul (q0⁻¹ * _), norm_mul (q0⁻¹ * _), hfac1, hfac2, mul_div_mul_left _ _ hpos]

private lemma eh_pi_om_shift (w : ℝ) : eh (Real.pi + om) w =
    (‖t2 ((w - wmax : ℝ) * I / 2)‖ / ‖t1 ((w - wmax : ℝ) * I / 2 + om)‖) ^ 2 := by
  have harg1 : (((Real.pi + om : ℝ) : ℂ) + (w : ℂ) * I - om) / 2 =
      ((w - wmax : ℝ) * I / 2) + Real.pi * tau0 := by
    rw [show Real.pi * tau0 = (wmax : ℂ) * I / 2 + Real.pi / 2 by linear_combination -wmax_half_I_eq]
    push_cast; ring
  have harg2 : (((Real.pi + om : ℝ) : ℂ) + (w : ℂ) * I + om) / 2 =
      ((w - wmax : ℝ) * I / 2 + om) + Real.pi * tau0 := by
    rw [show Real.pi * tau0 = (wmax : ℂ) * I / 2 + Real.pi / 2 by linear_combination -wmax_half_I_eq]
    push_cast; ring
  dsimp [eh, gamU]
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_pow, norm_div, harg1, harg2,
    t2_add_pi_tau, t1_add_pi_tau,
    norm_mul (q0⁻¹ * _), norm_mul (-q0⁻¹ * _),
    norm_mul q0⁻¹, norm_mul (-q0⁻¹), norm_neg, norm_inv, norm_q0,
    Complex.norm_exp, Complex.norm_exp]
  have heq : (-2 * ((w - wmax : ℝ) * I / 2) * I).re = (-2 * ((w - wmax : ℝ) * I / 2 + om) * I).re := by
    simp [mul_re, mul_im]
  have hpos : r0⁻¹ * Real.exp (-2 * ((w - wmax : ℝ) * I / 2 + om) * I).re ≠ 0 :=
    (mul_pos (inv_pos.mpr r0_pos) (Real.exp_pos _)).ne'
  rw [heq, mul_div_mul_left _ _ hpos]

private lemma hasDerivAt_log_ratio (f₁ f₂ : ℂ → ℂ) (hf₁ : Differentiable ℂ f₁) (hf₂ : Differentiable ℂ f₂)
    (w : ℝ) (h1 : f₁ (((w - wmax : ℝ) : ℂ) * I / 2) ≠ 0) (h2 : f₂ (((w - wmax : ℝ) : ℂ) * I / 2 + om) ≠ 0) :
    HasDerivAt (fun r : ℝ => Real.log (R_om ^ 2 + 1) -
      2 * (Real.log ‖f₁ (((r - wmax : ℝ) : ℂ) * I / 2 + 0)‖ -
           Real.log ‖f₂ (((r - wmax : ℝ) : ℂ) * I / 2 + om)‖))
      ((deriv f₁ (((w - wmax : ℝ) : ℂ) * I / 2) / f₁ (((w - wmax : ℝ) : ℂ) * I / 2) -
        deriv f₂ (((w - wmax : ℝ) : ℂ) * I / 2 + om) / f₂ (((w - wmax : ℝ) : ℂ) * I / 2 + om)).im) w := by
  have hd1 := hasDerivAt_log_norm_imag hf₁ 0 w (by simpa using h1)
  have hd2 := hasDerivAt_log_norm_imag hf₂ om w h2
  exact ((hasDerivAt_const w _).sub ((hd1.sub hd2).const_mul 2)).congr_deriv (by simp [Complex.sub_im]; ring)

private lemma hasDerivAt_log_ratio2 (f₁ f₂ : ℂ → ℂ) (hf₁ : Differentiable ℂ f₁) (hf₂ : Differentiable ℂ f₂)
    (w : ℝ) (h1 : f₁ (((w - wmax : ℝ) : ℂ) * I / 2) ≠ 0) (h2 : f₂ (((w - wmax : ℝ) : ℂ) * I / 2 + om) ≠ 0) :
    HasDerivAt (fun r : ℝ => (deriv f₁ (((r - wmax : ℝ) : ℂ) * I / 2) / f₁ (((r - wmax : ℝ) : ℂ) * I / 2) -
      deriv f₂ (((r - wmax : ℝ) : ℂ) * I / 2 + om) / f₂ (((r - wmax : ℝ) : ℂ) * I / 2 + om)).im)
      ((((deriv (deriv f₁) (((w - wmax : ℝ) : ℂ) * I / 2) * f₁ (((w - wmax : ℝ) : ℂ) * I / 2) -
          deriv f₁ (((w - wmax : ℝ) : ℂ) * I / 2) ^ 2) / f₁ (((w - wmax : ℝ) : ℂ) * I / 2) ^ 2 -
         (deriv (deriv f₂) (((w - wmax : ℝ) : ℂ) * I / 2 + om) * f₂ (((w - wmax : ℝ) : ℂ) * I / 2 + om) -
          deriv f₂ (((w - wmax : ℝ) : ℂ) * I / 2 + om) ^ 2) / f₂ (((w - wmax : ℝ) : ℂ) * I / 2 + om) ^ 2)).re / 2) w := by
  set z : ℂ := ((w - wmax : ℝ) : ℂ) * I / 2
  have hq1 := ((differentiable_deriv_c hf₁ z).hasDerivAt.div (hf₁ z).hasDerivAt h1).congr_deriv (by rw [sq])
  have hq2 := ((hasDerivAt_comp_add_c (differentiable_deriv_c hf₂) om z).div
    (hasDerivAt_comp_add_c hf₂ om z) h2).congr_deriv (by rw [sq])
  have hz : HasDerivAt (fun r : ℝ => ((r - wmax : ℝ) : ℂ) * I / 2) (I / 2 : ℂ) w :=
    (((hasDerivAt_id w).sub_const wmax).ofReal_comp.mul_const I).div_const 2 |>.congr_deriv (by norm_num)
  have hcomp0 := ((hq1.sub hq2).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt w hz
  change HasDerivAt _ ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) _) (I / 2)) w at hcomp0
  have hcomp : HasDerivAt ((deriv f₁ / f₁ - (fun u => deriv f₂ (u + ↑om)) / fun u => f₂ (u + ↑om)) ∘ fun r : ℝ => ((r - wmax : ℝ) : ℂ) * I / 2)
      ((((deriv (deriv f₁) z * f₁ z - deriv f₁ z ^ 2) / f₁ z ^ 2 -
          (deriv (deriv f₂) (z + ↑om) * f₂ (z + ↑om) - deriv f₂ (z + ↑om) ^ 2) / f₂ (z + ↑om) ^ 2) * (I / 2))) w :=
    hcomp0.congr_deriv (by simp [ContinuousLinearMap.smulRight_apply, sq]; ring)
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt w hcomp
  exact him.congr_deriv (by simp [Complex.mul_im, sq]; ring)

private lemma Hw_pi_om_ev :
    ∀ᶠ w in 𝓝[<] wmax, deriv (H_val (Real.pi + om)) w < 0 ∧ 0 < deriv (deriv (H_val (Real.pi + om))) w := by
  let G_pi : ℝ → ℝ := fun w => Real.log (R_om ^ 2 + 1) -
    2 * (Real.log ‖t2 (((w - wmax : ℝ) : ℂ) * I / 2 + 0)‖ -
         Real.log ‖t1 (((w - wmax : ℝ) : ℂ) * I / 2 + om)‖)
  have hc1 : Continuous (fun r : ℝ => t2 (((r - wmax : ℝ) : ℂ) * I / 2)) :=
    differentiable_t2.continuous.comp (by fun_prop)
  have hc2 : Continuous (fun r : ℝ => t1 (((r - wmax : ℝ) : ℂ) * I / 2 + om)) :=
    differentiable_t1.continuous.comp (by fun_prop)
  let U : Set ℝ := {r : ℝ | t2 (((r - wmax : ℝ) : ℂ) * I / 2) ≠ 0 ∧ t1 (((r - wmax : ℝ) : ℂ) * I / 2 + om) ≠ 0}
  have hU_open : IsOpen U := (isOpen_ne.preimage hc1).inter (isOpen_ne.preimage hc2)
  have hpi_eq_ev {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) : H_val (Real.pi + om) =ᶠ[𝓝 w] G_pi := by
    have hmem : w ∈ U := by
      refine ⟨?_, ?_⟩
      · intro h; apply t2_half_ne (Real.pi + om) hw0 hw1 (-om)
        have : (((Real.pi + om : ℝ) : ℂ) + (w : ℂ) * I + ((-om : ℝ) : ℂ)) / 2 =
            ((w - wmax : ℝ) : ℂ) * I / 2 + Real.pi * tau0 := by
          rw [show Real.pi * tau0 = (wmax : ℂ) * I / 2 + Real.pi / 2 by linear_combination -wmax_half_I_eq]
          push_cast; ring
        rw [this, t2_add_pi_tau, h, mul_zero]
      · intro h; apply t1_half_ne (Real.pi + om) hw0 hw1 om
        have : (((Real.pi + om : ℝ) : ℂ) + (w : ℂ) * I + (om : ℂ)) / 2 =
            ((w - wmax : ℝ) : ℂ) * I / 2 + om + Real.pi * tau0 := by
          rw [show Real.pi * tau0 = (wmax : ℂ) * I / 2 + Real.pi / 2 by linear_combination -wmax_half_I_eq]
          push_cast; ring
        rw [this, t1_add_pi_tau, h, mul_zero]
    filter_upwards [(isOpen_Ioo.inter hU_open).mem_nhds ⟨⟨hw0, hw1⟩, hmem⟩] with r hr
    change Real.log ((‖gam (Real.pi + om) r‖ ^ 2 + 1) / eh (Real.pi + om) r) =
      Real.log (R_om ^ 2 + 1) - 2 * (Real.log ‖t2 (((r - wmax : ℝ) : ℂ) * I / 2 + 0)‖ -
        Real.log ‖t1 (((r - wmax : ℝ) : ℂ) * I / 2 + om)‖)
    rw [gam_norm_pi_om hr.1.1 hr.1.2, eh_pi_om_shift r, add_zero,
      Real.log_div (by positivity) (sq_pos_of_pos (div_pos (norm_pos_iff.mpr hr.2.1) (norm_pos_iff.mpr hr.2.2))).ne',
      Real.log_pow, Real.log_div (norm_ne_zero_iff.mpr hr.2.1) (norm_ne_zero_iff.mpr hr.2.2)]
    norm_num
  have ht2_0_ne : t2 (0 : ℂ) ≠ 0 := t2_zero_ne
  have ht1_om_ne : t1 (om : ℂ) ≠ 0 := by rw [t1_ofReal]; exact_mod_cast t1R_om_pos.ne'
  have hU_wmax : wmax ∈ U := by
    refine ⟨?_, ?_⟩
    · simpa [sub_self] using ht2_0_ne
    · simpa [sub_self] using ht1_om_ne
  have hpi_d1_0 : deriv G_pi wmax = 0 := by
    rw [(hasDerivAt_log_ratio t2 t1 differentiable_t2 differentiable_t1 wmax hU_wmax.1 hU_wmax.2).deriv]
    have ht2d0 : deriv t2 0 = 0 := by rw [← Complex.ofReal_zero, deriv_t2_ofReal, t2Rd]; simp
    have ht1d : (deriv t1 om / t1 om).im = 0 := by rw [deriv_t1_ofReal, t1_ofReal, ← Complex.ofReal_div, Complex.ofReal_im]
    simp [sub_self, ht2d0, ht1d]
  let rhs_pi : ℝ → ℝ := fun r =>
    (((deriv (deriv t2) (((r - wmax : ℝ) : ℂ) * I / 2) * t2 (((r - wmax : ℝ) : ℂ) * I / 2) -
        deriv t2 (((r - wmax : ℝ) : ℂ) * I / 2) ^ 2) / t2 (((r - wmax : ℝ) : ℂ) * I / 2) ^ 2 -
       (deriv (deriv t1) (((r - wmax : ℝ) : ℂ) * I / 2 + om) * t1 (((r - wmax : ℝ) : ℂ) * I / 2 + om) -
        deriv t1 (((r - wmax : ℝ) : ℂ) * I / 2 + om) ^ 2) / t1 (((r - wmax : ℝ) : ℂ) * I / 2 + om) ^ 2)).re / 2
  have hd2_G_ev : ∀ᶠ r in 𝓝 wmax, deriv (deriv G_pi) r = rhs_pi r := by
    filter_upwards [hU_open.mem_nhds hU_wmax] with r hr
    have hev_r : deriv G_pi =ᶠ[𝓝 r] fun s => (deriv t2 (((s - wmax : ℝ) : ℂ) * I / 2) / t2 (((s - wmax : ℝ) : ℂ) * I / 2) -
        deriv t1 (((s - wmax : ℝ) : ℂ) * I / 2 + om) / t1 (((s - wmax : ℝ) : ℂ) * I / 2 + om)).im := by
      filter_upwards [hU_open.mem_nhds hr] with s hs
      exact (hasDerivAt_log_ratio t2 t1 differentiable_t2 differentiable_t1 s hs.1 hs.2).deriv
    rw [hev_r.deriv_eq, (hasDerivAt_log_ratio2 t2 t1 differentiable_t2 differentiable_t1 r hr.1 hr.2).deriv]
  have hpi_d2_0_pos : 0 < deriv (deriv G_pi) wmax := by
    rw [hd2_G_ev.self_of_nhds]; dsimp only [rhs_pi]
    have ht2d0 : deriv t2 0 = 0 := by rw [← Complex.ofReal_zero, deriv_t2_ofReal, t2Rd]; simp
    simp only [sub_self, Complex.ofReal_zero, zero_mul, zero_div, zero_add, ht2d0, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    rw [← Complex.ofReal_zero, t2_ofReal, deriv2_t2_ofReal, t1_ofReal, deriv_t1_ofReal, deriv2_t1_ofReal]
    have hcast : ((t2Rdd 0 : ℂ) * (t2R 0 : ℂ) / (t2R 0 : ℂ) ^ 2 -
        ((t1Rdd om : ℂ) * (t1R om : ℂ) - (t1Rd om : ℂ) ^ 2) / (t1R om : ℂ) ^ 2) =
        (((t2Rdd 0 / t2R 0 - (t1Rdd om / t1R om - (t1Rd om / t1R om) ^ 2)) : ℝ) : ℂ) := by
      push_cast; field_simp [t2R_zero_pos.ne', t1R_om_pos.ne']
    rw [hcast, Complex.ofReal_re]
    have h1 : 0 < t2Rdd 0 / t2R 0 := div_pos t2Rdd_zero_pos t2R_zero_pos
    have h2 : t1Rdd om / t1R om < 0 := div_neg_of_neg_of_pos t1Rdd_om_neg t1R_om_pos
    linarith [sq_nonneg (t1Rd om / t1R om)]
  have harg_c : Continuous (fun r : ℝ => ((r - wmax : ℝ) : ℂ) * I / 2) := by fun_prop
  have hcont_rhs : ContinuousAt rhs_pi wmax := by
    have h1 : ContinuousAt (fun r : ℝ => (deriv (deriv t2) (((r - wmax : ℝ) : ℂ) * I / 2) * t2 (((r - wmax : ℝ) : ℂ) * I / 2) -
        deriv t2 (((r - wmax : ℝ) : ℂ) * I / 2) ^ 2) / t2 (((r - wmax : ℝ) : ℂ) * I / 2) ^ 2) wmax :=
      ((((differentiable_deriv_c (differentiable_deriv_c differentiable_t2)).continuous.comp harg_c).mul
        hc1).sub (((differentiable_deriv_c differentiable_t2).continuous.comp harg_c).pow 2)).continuousAt.div
        (hc1.pow 2).continuousAt (pow_ne_zero 2 hU_wmax.1)
    have h2 : ContinuousAt (fun r : ℝ => (deriv (deriv t1) (((r - wmax : ℝ) : ℂ) * I / 2 + om) * t1 (((r - wmax : ℝ) : ℂ) * I / 2 + om) -
        deriv t1 (((r - wmax : ℝ) : ℂ) * I / 2 + om) ^ 2) / t1 (((r - wmax : ℝ) : ℂ) * I / 2 + om) ^ 2) wmax :=
      ((((differentiable_deriv_c (differentiable_deriv_c differentiable_t1)).continuous.comp (harg_c.add continuous_const)).mul
        hc2).sub (((differentiable_deriv_c differentiable_t1).continuous.comp (harg_c.add continuous_const)).pow 2)).continuousAt.div
        (hc2.pow 2).continuousAt (pow_ne_zero 2 hU_wmax.2)
    exact (Complex.continuous_re.continuousAt.comp (h1.sub h2)).div_const 2
  have hcont_d2 : ContinuousAt (deriv (deriv G_pi)) wmax :=
    hcont_rhs.congr (hd2_G_ev.mono fun _ h => h.symm)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((hcont_d2.eventually (Ioi_mem_nhds hpi_d2_0_pos)).and (hU_open.mem_nhds hU_wmax))
  filter_upwards [Ioo_mem_nhdsLT (max_lt wmax_pos (by linarith) : max 0 (wmax - δ) < wmax)] with w hw
  have hw0 : 0 < w := lt_of_le_of_lt (le_max_left _ _) hw.1
  have hwδ : wmax - δ < w := lt_of_le_of_lt (le_max_right _ _) hw.1
  have heq_w := hpi_eq_ev hw0 hw.2
  rw [heq_w.deriv_eq, heq_w.deriv.deriv_eq]
  have hwb : dist w wmax < δ := by rw [Real.dist_eq, abs_of_neg (by linarith [hw.2])]; linarith
  refine ⟨?_, (hδ hwb).1⟩
  have hmono : StrictMonoOn (deriv G_pi) (Icc w wmax) :=
    strictMonoOn_of_deriv_pos (convex_Icc w wmax)
      (fun t ht => by
        have htb : dist t wmax < δ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1, hwδ]
        have hdt : DifferentiableAt ℝ (deriv G_pi) t := by
          by_contra hnd; linarith [(hδ htb).1, deriv_zero_of_not_differentiableAt hnd]
        exact hdt.continuousAt.continuousWithinAt)
      (fun t ht => by
        have ht' := interior_Icc (a := w) (b := wmax) ▸ ht
        have htb : dist t wmax < δ := by rw [Real.dist_eq, abs_of_neg (by linarith [ht'.2])]; linarith [ht'.1, hwδ]
        exact (hδ htb).1)
  linarith [hmono ⟨le_rfl, hw.2.le⟩ ⟨hw.2.le, le_rfl⟩ hw.2, hpi_d1_0]

private lemma Hw_om_ev :
    ∀ᶠ w in 𝓝[<] wmax, 0 < deriv (H_val om) w ∧ 0 < deriv (deriv (H_val om)) w := by
  let G_om : ℝ → ℝ := fun w => Real.log (R_om ^ 2 + 1) -
    2 * (Real.log ‖t1 (((w - wmax : ℝ) : ℂ) * I / 2 + 0)‖ -
         Real.log ‖t2 (((w - wmax : ℝ) : ℂ) * I / 2 + om)‖)
  have hc1 : Continuous (fun r : ℝ => t1 (((r - wmax : ℝ) : ℂ) * I / 2)) :=
    differentiable_t1.continuous.comp (by fun_prop)
  have hc2 : Continuous (fun r : ℝ => t2 (((r - wmax : ℝ) : ℂ) * I / 2 + om)) :=
    differentiable_t2.continuous.comp (by fun_prop)
  let U : Set ℝ := {r : ℝ | t1 (((r - wmax : ℝ) : ℂ) * I / 2) ≠ 0 ∧ t2 (((r - wmax : ℝ) : ℂ) * I / 2 + om) ≠ 0}
  have hU_open : IsOpen U := (isOpen_ne.preimage hc1).inter (isOpen_ne.preimage hc2)
  have hom_mem {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) : w ∈ U := by
    have hp : 0 < Real.pi * imTau := mul_pos Real.pi_pos (by norm_num [imTau])
    refine ⟨?_, ?_⟩
    · intro h0
      obtain ⟨m, n, hmn⟩ := (t1_zero_iff _).mp h0
      have him := congrArg Complex.im hmn
      have hw_eq : (w - wmax) / 2 = (n : ℝ) * (Real.pi * imTau) := by
        simp [tau0, mul_im, add_im, mul_re, add_re, div_ofNat_im] at him; linarith
      have hn0 : (n : ℝ) < 0 := by nlinarith [hw1, hw_eq, hp]
      have hn1 : (-1 : ℝ) < (n : ℝ) := by have hwm : wmax = 2 * Real.pi * imTau := rfl; nlinarith [hw0, hw_eq, hp, hwm]
      have : -1 < n ∧ n < 0 := ⟨by exact_mod_cast hn1, by exact_mod_cast hn0⟩
      omega
    · intro h0
      obtain ⟨m, n, hmn⟩ := (t2_zero_iff _).mp h0
      have him := congrArg Complex.im hmn
      have hw_eq : (w - wmax) / 2 = (n : ℝ) * (Real.pi * imTau) := by
        simp [tau0, mul_im, add_im, mul_re, add_re, div_ofNat_im] at him; linarith
      have hn0 : (n : ℝ) < 0 := by nlinarith [hw1, hw_eq, hp]
      have hn1 : (-1 : ℝ) < (n : ℝ) := by have hwm : wmax = 2 * Real.pi * imTau := rfl; nlinarith [hw0, hw_eq, hp, hwm]
      have : -1 < n ∧ n < 0 := ⟨by exact_mod_cast hn1, by exact_mod_cast hn0⟩
      omega
  have hom_eq_ev {w : ℝ} (hw0 : 0 < w) (hw1 : w < wmax) : H_val om =ᶠ[𝓝 w] G_om := by
    filter_upwards [(isOpen_Ioo.inter hU_open).mem_nhds ⟨⟨hw0, hw1⟩, hom_mem hw0 hw1⟩] with r hr
    change Real.log ((‖gam om r‖ ^ 2 + 1) / eh om r) =
      Real.log (R_om ^ 2 + 1) - 2 * (Real.log ‖t1 (((r - wmax : ℝ) : ℂ) * I / 2 + 0)‖ -
        Real.log ‖t2 (((r - wmax : ℝ) : ℂ) * I / 2 + om)‖)
    rw [gam_norm_om hr.1.1 hr.1.2, eh_om_shift r, add_zero,
      Real.log_div (by positivity) (sq_pos_of_pos (div_pos (norm_pos_iff.mpr hr.2.1) (norm_pos_iff.mpr hr.2.2))).ne',
      Real.log_pow, Real.log_div (norm_ne_zero_iff.mpr hr.2.1) (norm_ne_zero_iff.mpr hr.2.2)]
    norm_num
  have harg_c : Continuous (fun r : ℝ => ((r - wmax : ℝ) : ℂ) * I / 2) := by fun_prop
  have harg_lim : Tendsto (fun w : ℝ => ((w - wmax : ℝ) : ℂ) * I / 2) (𝓝[<] wmax) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by have ht := harg_c.continuousAt.tendsto (x := wmax)
          rw [show ((wmax - wmax : ℝ) : ℂ) * I / 2 = 0 by simp] at ht
          exact ht.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with w hw
          exact div_ne_zero (mul_ne_zero (by exact_mod_cast sub_ne_zero.mpr (Set.mem_Iio.mp hw).ne) I_ne_zero) two_ne_zero)
  have hq_lim : Tendsto (fun z : ℂ => t1 z / z) (𝓝[≠] 0) (𝓝 (deriv t1 0)) := by
    have h := (differentiable_t1 0).hasDerivAt.tendsto_slope_zero
    exact (by simpa [slope_def_field, t1_zero] using h : Tendsto (fun z : ℂ => z⁻¹ * t1 z) _ _).congr
      fun z => by rw [div_eq_inv_mul]
  have hdt_lim : Tendsto (fun z : ℂ => deriv t1 z) (𝓝[≠] 0) (𝓝 (deriv t1 0)) :=
    ((differentiable_deriv_c differentiable_t1).continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hdt1_0_ne : deriv t1 0 ≠ 0 := deriv_t1_zero_ne
  have hsub0 : Tendsto (fun w : ℝ => wmax - w) (𝓝[<] wmax) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by have ht : Tendsto (fun w : ℝ => wmax - w) (𝓝 wmax) (𝓝 (wmax - wmax)) :=
            (continuous_const.sub continuous_id).continuousAt.tendsto
          rw [sub_self] at ht; exact ht.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with w hw; exact Set.mem_Ioi.mpr (sub_pos.mpr (Set.mem_Iio.mp hw)))
  have hlim_d1 : Tendsto (fun w => deriv (H_val om) w) (𝓝[<] wmax) atTop := by
    have hg0 : Tendsto (fun w : ℝ => (deriv t1 (((w - wmax : ℝ) : ℂ) * I / 2) / t1 (((w - wmax : ℝ) : ℂ) * I / 2)) *
        (((w - wmax : ℝ) : ℂ) * I / 2)) (𝓝[<] wmax) (𝓝 1) := by
      have hrat := hdt_lim.div hq_lim hdt1_0_ne
      rw [div_self hdt1_0_ne] at hrat
      exact (hrat.comp harg_lim).congr fun w => by
        dsimp only [Function.comp_def, Pi.div_apply]
        rw [div_div_eq_mul_div]; ring
    have hterm2 : Tendsto (fun w : ℝ => (deriv t2 (((w - wmax : ℝ) : ℂ) * I / 2 + om) / t2 (((w - wmax : ℝ) : ℂ) * I / 2 + om)).im)
        (𝓝[<] wmax) (𝓝 0) := by
      have hc : ContinuousAt (fun w : ℝ => (deriv t2 (((w - wmax : ℝ) : ℂ) * I / 2 + om) / t2 (((w - wmax : ℝ) : ℂ) * I / 2 + om)).im) wmax :=
        Complex.continuous_im.continuousAt.comp
          (((differentiable_deriv_c differentiable_t2).continuous.comp (harg_c.add continuous_const)).continuousAt.div
            hc2.continuousAt (by simpa [sub_self] using t2_om_ne))
      have h0 : (deriv t2 (((wmax - wmax : ℝ) : ℂ) * I / 2 + om) / t2 (((wmax - wmax : ℝ) : ℂ) * I / 2 + om)).im = 0 := by
        simp [sub_self, deriv_t2_om]
      exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
    have hinv : Tendsto (fun w : ℝ => 2 / (wmax - w)) (𝓝[<] wmax) atTop := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds.pos_mul_atTop two_pos (tendsto_inv_nhdsGT_zero.comp hsub0))
    have h1_eq : Tendsto (fun w : ℝ => deriv (H_val om) w * (wmax - w) / 2) (𝓝[<] wmax) (𝓝 1) := by
      have hlhs := (Complex.reCLM.continuous.continuousAt.tendsto.comp hg0).sub
        (hterm2.mul ((hsub0.mono_right nhdsWithin_le_nhds).div_const 2))
      simp only [Complex.reCLM_apply, Complex.one_re, zero_mul, sub_zero] at hlhs
      refine hlhs.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT wmax_pos] with w hwm
      have hw := hom_mem hwm.1 hwm.2
      rw [(hom_eq_ev hwm.1 hwm.2).deriv_eq, (hasDerivAt_log_ratio t1 t2 differentiable_t1 differentiable_t2 w hw.1 hw.2).deriv,
        Complex.sub_im]
      have hre : (deriv t1 (((w - wmax : ℝ) : ℂ) * I / 2) / t1 (((w - wmax : ℝ) : ℂ) * I / 2) *
          (((w - wmax : ℝ) : ℂ) * I / 2)).re =
          (deriv t1 (((w - wmax : ℝ) : ℂ) * I / 2) / t1 (((w - wmax : ℝ) : ℂ) * I / 2)).im * (wmax - w) / 2 := by
        simp [Complex.mul_re]; ring
      dsimp only [Function.comp_def, Complex.reCLM_apply]; rw [hre]; ring
    exact (h1_eq.pos_mul_atTop one_pos hinv).congr' (by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hne : wmax - w ≠ 0 := sub_ne_zero.mpr (Set.mem_Iio.mp hw).ne'
      field_simp [hne])
  have hlim_d2 : Tendsto (fun w => deriv (deriv (H_val om)) w) (𝓝[<] wmax) atTop := by
    have hg_sq : Tendsto (fun w : ℝ =>
        ((deriv (deriv t1) (((w - wmax : ℝ) : ℂ) * I / 2) * t1 (((w - wmax : ℝ) : ℂ) * I / 2) -
          deriv t1 (((w - wmax : ℝ) : ℂ) * I / 2) ^ 2) / t1 (((w - wmax : ℝ) : ℂ) * I / 2) ^ 2) *
          ((((w - wmax : ℝ) : ℂ) * I / 2) ^ 2)) (𝓝[<] wmax) (𝓝 (-1)) := by
      have hd2t : Tendsto (fun z : ℂ => deriv (deriv t1) z * z) (𝓝[≠] 0) (𝓝 0) := by
        have ht : Tendsto (fun z : ℂ => deriv (deriv t1) z * z) (𝓝 0) (𝓝 (deriv (deriv t1) 0 * 0)) :=
          ((differentiable_deriv_c (differentiable_deriv_c differentiable_t1)).continuous.mul continuous_id).continuousAt.tendsto
        simpa using ht.mono_left nhdsWithin_le_nhds
      have hlim_c := ((hd2t.mul hq_lim).sub (hdt_lim.pow 2)).div (hq_lim.pow 2) (pow_ne_zero 2 hdt1_0_ne)
      have hval1 : (0 * deriv t1 0 - deriv t1 0 ^ 2) / deriv t1 0 ^ 2 = -1 := by
        rw [zero_mul, zero_sub, neg_div, div_self (pow_ne_zero 2 hdt1_0_ne)]
      rw [hval1] at hlim_c
      exact (hlim_c.comp harg_lim).congr' (by
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hwm_ne : ((w - wmax : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (Set.mem_Iio.mp hw).ne
        dsimp only [Function.comp_def, Pi.div_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
        field_simp [hwm_ne, I_ne_zero, two_ne_zero])
    have hterm2 : Tendsto (fun w : ℝ =>
        ((deriv (deriv t2) (((w - wmax : ℝ) : ℂ) * I / 2 + om) * t2 (((w - wmax : ℝ) : ℂ) * I / 2 + om) -
          deriv t2 (((w - wmax : ℝ) : ℂ) * I / 2 + om) ^ 2) / t2 (((w - wmax : ℝ) : ℂ) * I / 2 + om) ^ 2).re *
          (wmax - w) ^ 2 / 4) (𝓝[<] wmax) (𝓝 0) := by
      have hc : ContinuousAt (fun w : ℝ =>
          ((deriv (deriv t2) (((w - wmax : ℝ) : ℂ) * I / 2 + om) * t2 (((w - wmax : ℝ) : ℂ) * I / 2 + om) -
            deriv t2 (((w - wmax : ℝ) : ℂ) * I / 2 + om) ^ 2) / t2 (((w - wmax : ℝ) : ℂ) * I / 2 + om) ^ 2).re) wmax :=
        Complex.continuous_re.continuousAt.comp
          (((((differentiable_deriv_c (differentiable_deriv_c differentiable_t2)).continuous.comp (harg_c.add continuous_const)).mul
            hc2).sub (((differentiable_deriv_c differentiable_t2).continuous.comp (harg_c.add continuous_const)).pow 2)).continuousAt.div
            (hc2.pow 2).continuousAt (pow_ne_zero 2 (by simpa [sub_self] using t2_om_ne)))
      have hp := (hc.tendsto.mono_left nhdsWithin_le_nhds).mul (((hsub0.mono_right nhdsWithin_le_nhds).pow 2).div_const 4)
      simp only [zero_pow two_ne_zero, zero_div, mul_zero] at hp
      exact hp.congr fun w => by ring
    have hinv2 : Tendsto (fun w : ℝ => 2 / (wmax - w) ^ 2) (𝓝[<] wmax) atTop := by
      have hsub2 : Tendsto (fun w : ℝ => (wmax - w) ^ 2) (𝓝[<] wmax) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (hsub0.mono_right nhdsWithin_le_nhds).pow 2)
          (by filter_upwards [self_mem_nhdsWithin] with w hw; exact sq_pos_of_pos (by linarith [Set.mem_Iio.mp hw]))
      simpa [div_eq_mul_inv] using (tendsto_const_nhds.pos_mul_atTop two_pos (tendsto_inv_nhdsGT_zero.comp hsub2))
    have h1_eq : Tendsto (fun w : ℝ => deriv (deriv (H_val om)) w * (wmax - w) ^ 2 / 2) (𝓝[<] wmax) (𝓝 1) := by
      have hlhs := (Complex.reCLM.continuous.continuousAt.tendsto.comp hg_sq).neg.sub hterm2
      simp only [Complex.reCLM_apply, Complex.neg_re, Complex.one_re, neg_neg, sub_zero] at hlhs
      refine hlhs.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT wmax_pos] with w hwm
      have hw := hom_mem hwm.1 hwm.2
      have hev_d : deriv (H_val om) =ᶠ[𝓝 w] fun r => (deriv t1 (((r - wmax : ℝ) : ℂ) * I / 2) / t1 (((r - wmax : ℝ) : ℂ) * I / 2) -
          deriv t2 (((r - wmax : ℝ) : ℂ) * I / 2 + om) / t2 (((r - wmax : ℝ) : ℂ) * I / 2 + om)).im := by
        filter_upwards [(isOpen_Ioo.inter hU_open).mem_nhds ⟨hwm, hw⟩] with r hr
        rw [(hom_eq_ev hr.1.1 hr.1.2).deriv_eq, (hasDerivAt_log_ratio t1 t2 differentiable_t1 differentiable_t2 r hr.2.1 hr.2.2).deriv]
      rw [hev_d.deriv_eq, (hasDerivAt_log_ratio2 t1 t2 differentiable_t1 differentiable_t2 w hw.1 hw.2).deriv]
      have hsq_z : (((w - wmax : ℝ) : ℂ) * I / 2) ^ 2 = -(((wmax - w) ^ 2 / 4 : ℝ) : ℂ) := by
        push_cast; rw [div_pow, mul_pow, I_sq]; ring
      dsimp only [Function.comp_def, Complex.reCLM_apply]
      rw [hsq_z, mul_neg, Complex.neg_re, neg_neg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_re]
      ring
    exact (h1_eq.pos_mul_atTop one_pos hinv2).congr' (by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hne : wmax - w ≠ 0 := sub_ne_zero.mpr (Set.mem_Iio.mp hw).ne'
      field_simp [hne])
  exact (hlim_d1.eventually_gt_atTop 0).and (hlim_d2.eventually_gt_atTop 0)

lemma Hw_sign_change :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < wmax ∧
      0 < deriv (H_val om) w₀ ∧
      deriv (H_val (Real.pi + om)) w₀ < 0 ∧
      0 < deriv (deriv (H_val om)) w₀ ∧
      0 < deriv (deriv (H_val (Real.pi + om))) w₀ := by
  have hall : ∀ᶠ w in 𝓝[<] wmax, w ∈ Ioo 0 wmax ∧ (0 < deriv (H_val om) w ∧ 0 < deriv (deriv (H_val om)) w) ∧
      (deriv (H_val (Real.pi + om)) w < 0 ∧ 0 < deriv (deriv (H_val (Real.pi + om))) w) :=
    Filter.Eventually.and (Ioo_mem_nhdsLT wmax_pos) (Hw_om_ev.and Hw_pi_om_ev)
  obtain ⟨w0, ⟨hw0, hw1⟩, ⟨hd1, hd2⟩, ⟨hp1, hp2⟩⟩ := hall.exists
  exact ⟨w0, hw0, hw1, hd1, hp1, hd2, hp2⟩

end Gromov.EqualMetrics.ThetaSurface
end
