module

public import MassGap.QuantumRigidity.SUNPlaquetteCommutator
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius
open Real Set Finset Topology
open YMMassGap.SUNRigidity
open YMMassGap.QuantumRigidity.SUNHamiltonianForm
open YMMassGap.QuantumRigidity.SUNPlaquetteComm

namespace Digitization.AgmonWeight

def agmonF (q : ℝ) : ℝ := q * Real.arsinh q - Real.sqrt (1 + q ^ 2) + 1

def agmonPhi (α g q : ℝ) : ℝ := α * (g ^ 2)⁻¹ * agmonF (g ^ 2 * q)

theorem agmonF_zero : agmonF 0 = 0 := by
  simp [agmonF, Real.arsinh_zero]

theorem agmonF_hasDerivAt (q : ℝ) : HasDerivAt agmonF (Real.arsinh q) q := by
  unfold agmonF
  have h1 : HasDerivAt (fun x : ℝ => x * Real.arsinh x)
      (1 * Real.arsinh q + q * (Real.sqrt (1 + q ^ 2))⁻¹) q :=
    (hasDerivAt_id q).mul (Real.hasDerivAt_arsinh q)
  have hpos : 0 < 1 + q ^ 2 := by positivity
  have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2))
      ((2 * q) / (2 * Real.sqrt (1 + q ^ 2))) q := by
    have hsq : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * q) q := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * q) q := by
        simpa [pow_one] using hasDerivAt_pow 2 q
      have hadd := (hasDerivAt_const q (1 : ℝ)).add hp
      rw [zero_add] at hadd
      exact hadd
    exact hsq.sqrt hpos.ne'
  have h3 := (h1.sub h2).add (hasDerivAt_const q (1 : ℝ))
  apply h3.congr_deriv
  have hs : Real.sqrt (1 + q ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hs]
  ring

theorem agmonF_mono : MonotoneOn agmonF (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · exact (continuous_iff_continuousAt.mpr fun x => (agmonF_hasDerivAt x).continuousAt).continuousOn
  · exact fun x _ => (agmonF_hasDerivAt x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(agmonF_hasDerivAt x).deriv]
    exact Real.arsinh_nonneg_iff.mpr hx.le

theorem agmonF_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ agmonF q := by
  rw [← agmonF_zero]
  exact agmonF_mono (le_refl 0) hq hq

theorem arsinh_le_self {q : ℝ} (hq : 0 ≤ q) : Real.arsinh q ≤ q := by
  rw [← Real.sinh_le_sinh, Real.sinh_arsinh]
  have hmono : MonotoneOn (fun x : ℝ => Real.sinh x - x) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · intro x _
      exact ((Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)).differentiableAt.differentiableWithinAt
    · intro x _
      have hd : HasDerivAt (fun y : ℝ => Real.sinh y - y) (Real.cosh x - 1) x :=
        (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
      rw [hd.deriv]
      linarith [Real.one_le_cosh x]
  have h0 := hmono (le_refl 0) hq hq
  simp only [Real.sinh_zero, sub_self] at h0
  linarith

theorem agmonF_le_half_sq {q : ℝ} (hq : 0 ≤ q) : agmonF q ≤ q ^ 2 / 2 := by
  have hmono : MonotoneOn (fun x : ℝ => x ^ 2 / 2 - agmonF x) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (((continuous_id.pow 2).div_const 2).sub
        (continuous_iff_continuousAt.mpr fun x => (agmonF_hasDerivAt x).continuousAt)).continuousOn
    · intro x _
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
        have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
          simpa [pow_one] using hasDerivAt_pow 2 x
        convert hp.div_const 2 using 1; ring
      exact (hsq.sub (agmonF_hasDerivAt x)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
        have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
          simpa [pow_one] using hasDerivAt_pow 2 x
        convert hp.div_const 2 using 1; ring
      have hd : HasDerivAt (fun y : ℝ => y ^ 2 / 2 - agmonF y) (x - Real.arsinh x) x :=
        hsq.sub (agmonF_hasDerivAt x)
      rw [hd.deriv]
      linarith [arsinh_le_self hx.le]
  have h0 := hmono (le_refl 0) hq hq
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, agmonF_zero, sub_self] at h0
  linarith

theorem agmonF_ge_small {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    q ^ 2 / (2 * Real.sqrt 2) ≤ agmonF q := by
  have harsinh : ∀ x ∈ Icc (0 : ℝ) 1, x / Real.sqrt 2 ≤ Real.arsinh x := by
    have hmono : MonotoneOn (fun x : ℝ => Real.arsinh x - x / Real.sqrt 2) (Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · exact (Real.continuous_arsinh.sub (continuous_id.div_const _)).continuousOn
      · intro x _
        exact ((Real.hasDerivAt_arsinh x).sub
          ((hasDerivAt_id x).div_const _)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hd : HasDerivAt (fun y : ℝ => Real.arsinh y - y / Real.sqrt 2)
            ((Real.sqrt (1 + x ^ 2))⁻¹ - 1 / Real.sqrt 2) x :=
          (Real.hasDerivAt_arsinh x).sub ((hasDerivAt_id x).div_const _)
        rw [hd.deriv, one_div]
        have hle : Real.sqrt (1 + x ^ 2) ≤ Real.sqrt 2 := by
          apply Real.sqrt_le_sqrt
          nlinarith [hx.1, hx.2]
        have hpos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
        linarith [inv_anti₀ hpos hle]
    intro x hx
    have h0 := hmono ⟨le_refl 0, by norm_num⟩ hx hx.1
    simp only [Real.arsinh_zero, zero_div, sub_self] at h0
    linarith
  have hmono : MonotoneOn (fun x : ℝ => agmonF x - x ^ 2 / (2 * Real.sqrt 2)) (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact ((continuous_iff_continuousAt.mpr fun x => (agmonF_hasDerivAt x).continuousAt).sub
        ((continuous_id.pow 2).div_const _)).continuousOn
    · intro x _
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / (2 * Real.sqrt 2)) (x / Real.sqrt 2) x := by
        have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
          simpa [pow_one] using hasDerivAt_pow 2 x
        convert hp.div_const (2 * Real.sqrt 2) using 1
        have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hs]
      exact ((agmonF_hasDerivAt x).sub hsq).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2 / (2 * Real.sqrt 2)) (x / Real.sqrt 2) x := by
        have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
          simpa [pow_one] using hasDerivAt_pow 2 x
        convert hp.div_const (2 * Real.sqrt 2) using 1
        have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hs]
      have hd : HasDerivAt (fun y : ℝ => agmonF y - y ^ 2 / (2 * Real.sqrt 2))
          (Real.arsinh x - x / Real.sqrt 2) x :=
        (agmonF_hasDerivAt x).sub hsq
      rw [hd.deriv]
      linarith [harsinh x ⟨hx.1.le, hx.2.le⟩]
  have h0 := hmono ⟨le_refl 0, by norm_num⟩ ⟨hq0, hq1⟩ hq0
  simp only [agmonF_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, sub_self] at h0
  linarith

theorem arsinh_ge_log_one_add {q : ℝ} (hq : 1 ≤ q) : Real.log (1 + q) ≤ Real.arsinh q := by
  unfold Real.arsinh
  apply Real.log_le_log (by linarith)
  have hsq : 1 ≤ Real.sqrt (1 + q ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + q ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q])
  linarith

theorem arsinh_le_two_log_one_add {q : ℝ} (hq : 0 ≤ q) :
    Real.arsinh q ≤ 2 * Real.log (1 + q) := by
  unfold Real.arsinh
  rw [show (2 : ℝ) * Real.log (1 + q) = ((2 : ℕ) : ℝ) * Real.log (1 + q) by norm_num, ← Real.log_pow]
  apply Real.log_le_log (by positivity)
  have hsq : Real.sqrt (1 + q ^ 2) ≤ 1 + q := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 + q)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  nlinarith

theorem agmonF_le_two_mul_log {q : ℝ} (hq : 0 ≤ q) :
    agmonF q ≤ 2 * q * Real.log (1 + q) := by
  unfold agmonF
  have h1 : 1 ≤ Real.sqrt (1 + q ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + q ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q])
  have h2 := mul_le_mul_of_nonneg_left (arsinh_le_two_log_one_add hq) hq
  linarith

theorem two_thirds_lt_log_two : (2 : ℝ) / 3 < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3 : Real.exp (2 / 3 : ℝ) ^ 3 < 2 ^ 3 := by
    rw [← Real.exp_natCast_mul]
    have hmul : ((3 : ℕ) : ℝ) * (2 / 3 : ℝ) = 2 := by norm_num
    rw [hmul, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  nlinarith [Real.exp_pos (2 / 3 : ℝ), sq_nonneg (Real.exp (2 / 3 : ℝ) - 2)]

theorem agmonF_ge_large {q : ℝ} (hq : 1 ≤ q) :
    q * Real.log (1 + q) / 4 ≤ agmonF q := by
  have h1 : 1 * Real.log (1 + 1) / 4 ≤ agmonF 1 := by
    unfold agmonF
    have har : Real.log 2 ≤ Real.arsinh 1 := by
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using arsinh_ge_log_one_add (le_refl 1)
    have hsq : Real.sqrt (1 + 1 ^ 2) < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hlog := two_thirds_lt_log_two
    norm_num at har hsq ⊢
    linarith
  have hmono : MonotoneOn (fun x : ℝ => agmonF x - x * Real.log (1 + x) / 4) (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · have hc1 : ContinuousOn agmonF (Ici 1) :=
        (continuous_iff_continuousAt.mpr fun x => (agmonF_hasDerivAt x).continuousAt).continuousOn
      have hc2 : ContinuousOn (fun x : ℝ => x * Real.log (1 + x) / 4) (Ici 1) := by
        refine (continuousOn_id.mul ?_).div_const 4
        exact (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id))
          (fun x hx => ne_of_gt (by have h1 : (1 : ℝ) ≤ x := mem_Ici.mp hx; dsimp; linarith))
      exact hc1.sub hc2
    · intro x hx
      rw [interior_Ici] at hx
      have hx1 : (1 : ℝ) < x := mem_Ioi.mp hx
      have hpos : 1 + x ≠ 0 := ne_of_gt (by linarith)
      have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) ((1 + x)⁻¹) x := by
        have hcomp : HasDerivAt (fun y : ℝ => Real.log (1 + y)) ((1 + x)⁻¹ * (0 + 1)) x :=
          (Real.hasDerivAt_log hpos).comp x ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x))
        exact hcomp.congr_deriv (by ring)
      have hprod : HasDerivAt (fun y : ℝ => y * Real.log (1 + y) / 4)
          ((1 * Real.log (1 + x) + x * (1 + x)⁻¹) / 4) x :=
        ((hasDerivAt_id x).mul hlog).div_const 4
      exact ((agmonF_hasDerivAt x).sub hprod).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx1 : (1 : ℝ) < x := mem_Ioi.mp hx
      have hpos : 0 < 1 + x := by linarith
      have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) ((1 + x)⁻¹) x := by
        have hcomp : HasDerivAt (fun y : ℝ => Real.log (1 + y)) ((1 + x)⁻¹ * (0 + 1)) x :=
          (Real.hasDerivAt_log hpos.ne').comp x ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x))
        exact hcomp.congr_deriv (by ring)
      have hprod : HasDerivAt (fun y : ℝ => y * Real.log (1 + y) / 4)
          ((1 * Real.log (1 + x) + x * (1 + x)⁻¹) / 4) x :=
        ((hasDerivAt_id x).mul hlog).div_const 4
      have hd : HasDerivAt (fun y : ℝ => agmonF y - y * Real.log (1 + y) / 4)
          (Real.arsinh x - (1 * Real.log (1 + x) + x * (1 + x)⁻¹) / 4) x :=
        (agmonF_hasDerivAt x).sub hprod
      rw [hd.deriv]
      have har := arsinh_ge_log_one_add hx1.le
      have hlog2 : Real.log 2 ≤ Real.log (1 + x) := Real.log_le_log (by norm_num) (by linarith)
      have hfrac : x * (1 + x)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hpos]; linarith
      have hl := two_thirds_lt_log_two
      linarith
  have hge := hmono (le_refl 1) hq hq
  linarith

theorem sinh_mul_le {c x : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx : 0 ≤ x) :
    Real.sinh (c * x) ≤ c * Real.sinh x := by
  have hmono : MonotoneOn (fun y : ℝ => c * Real.sinh y - Real.sinh (c * y)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuous_const.mul Real.continuous_sinh).sub
        (Real.continuous_sinh.comp (continuous_const.mul continuous_id))).continuousOn
    · intro y _
      have hd1 : HasDerivAt (fun t : ℝ => c * Real.sinh t) (c * Real.cosh y) y :=
        (Real.hasDerivAt_sinh y).const_mul c
      have hd2 : HasDerivAt (fun t : ℝ => Real.sinh (c * t)) (Real.cosh (c * y) * c) y := by
        have hcomp : HasDerivAt (fun t : ℝ => Real.sinh (c * t)) (Real.cosh (c * y) * (c * 1)) y :=
          (Real.hasDerivAt_sinh (c * y)).comp y ((hasDerivAt_id y).const_mul c)
        exact hcomp.congr_deriv (by ring)
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy0 : 0 < y := mem_Ioi.mp hy
      have hd1 : HasDerivAt (fun t : ℝ => c * Real.sinh t) (c * Real.cosh y) y :=
        (Real.hasDerivAt_sinh y).const_mul c
      have hd2 : HasDerivAt (fun t : ℝ => Real.sinh (c * t)) (Real.cosh (c * y) * c) y := by
        have hcomp : HasDerivAt (fun t : ℝ => Real.sinh (c * t)) (Real.cosh (c * y) * (c * 1)) y :=
          (Real.hasDerivAt_sinh (c * y)).comp y ((hasDerivAt_id y).const_mul c)
        exact hcomp.congr_deriv (by ring)
      have hd : HasDerivAt (fun t : ℝ => c * Real.sinh t - Real.sinh (c * t))
          (c * Real.cosh y - Real.cosh (c * y) * c) y := hd1.sub hd2
      rw [hd.deriv]
      have hcy : c * y ≤ y := by nlinarith
      have hcosh : Real.cosh (c * y) ≤ Real.cosh y := by
        have hcm : MonotoneOn Real.cosh (Ici 0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
          · exact Real.continuous_cosh.continuousOn
          · intro z _; exact (Real.hasDerivAt_cosh z).differentiableAt.differentiableWithinAt
          · intro z hz
            rw [interior_Ici] at hz
            rw [(Real.hasDerivAt_cosh z).deriv]
            exact Real.sinh_nonneg_iff.mpr hz.le
        exact hcm (mul_nonneg hc0 hy0.le) hy0.le hcy
      nlinarith
  have h0 := hmono (le_refl 0) hx hx
  simp only [mul_zero, Real.sinh_zero, sub_self] at h0
  linarith

theorem rel_sq_diff_eq_sinh {w1 w2 : ℝ} (h1 : 0 < w1) (h2 : 0 < w2) :
    (w1 - w2) ^ 2 / (w1 * w2) = 4 * Real.sinh ((Real.log w1 - Real.log w2) / 2) ^ 2 := by
  have he : Real.exp ((Real.log w1 - Real.log w2) / 2) ^ 2 = w1 / w2 := by
    rw [← Real.exp_natCast_mul]
    have hmul : ((2 : ℕ) : ℝ) * ((Real.log w1 - Real.log w2) / 2) = Real.log w1 - Real.log w2 := by
      push_cast; ring
    rw [hmul, Real.exp_sub, Real.exp_log h1, Real.exp_log h2]
  have he' : Real.exp (-((Real.log w1 - Real.log w2) / 2)) ^ 2 = w2 / w1 := by
    rw [Real.exp_neg, inv_pow, he, inv_div]
  rw [Real.sinh_eq]
  have hsq : 4 * ((Real.exp ((Real.log w1 - Real.log w2) / 2) -
      Real.exp (-((Real.log w1 - Real.log w2) / 2))) / 2) ^ 2 =
      Real.exp ((Real.log w1 - Real.log w2) / 2) ^ 2 +
        Real.exp (-((Real.log w1 - Real.log w2) / 2)) ^ 2 - 2 := by
    have hprod : Real.exp ((Real.log w1 - Real.log w2) / 2) *
        Real.exp (-((Real.log w1 - Real.log w2) / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have halg : ∀ a b : ℝ, 4 * ((a - b) / 2) ^ 2 = a ^ 2 + b ^ 2 - 2 * (a * b) := fun a b => by ring
    rw [halg, hprod, mul_one]
  rw [hsq, he, he']
  field_simp [h1.ne', h2.ne']
  ring

theorem agmonPhi_hasDerivAt (α : ℝ) {g : ℝ} (hg : 0 < g) (q : ℝ) :
    HasDerivAt (agmonPhi α g) (α * Real.arsinh (g ^ 2 * q)) q := by
  unfold agmonPhi
  have h1 : HasDerivAt (fun x : ℝ => agmonF (g ^ 2 * x)) (Real.arsinh (g ^ 2 * q) * g ^ 2) q := by
    have hcomp : HasDerivAt (fun x : ℝ => agmonF (g ^ 2 * x)) (Real.arsinh (g ^ 2 * q) * (g ^ 2 * 1)) q :=
      (agmonF_hasDerivAt (g ^ 2 * q)).comp q ((hasDerivAt_id q).const_mul (g ^ 2))
    exact hcomp.congr_deriv (by ring)
  have h2 := h1.const_mul (α * (g ^ 2)⁻¹)
  apply h2.congr_deriv
  have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hg.ne'
  field_simp [hg2]

theorem agmonPhi_diff_le {α g J q1 q2 : ℝ} (hα : 0 ≤ α) (hg : 0 < g)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hdiff : |q1 - q2| ≤ J) :
    |agmonPhi α g q1 - agmonPhi α g q2| ≤ α * J * Real.arsinh (g ^ 2 * (q1 + J)) := by
  have hJ : 0 ≤ J := (abs_nonneg _).trans hdiff
  wlog hle : q1 ≤ q2 generalizing q1 q2
  · push Not at hle
    have h1 := this hq2 hq1 (by rwa [abs_sub_comm]) hle.le
    rw [abs_sub_comm]
    refine h1.trans ?_
    have hmono : Real.arsinh (g ^ 2 * (q2 + J)) ≤ Real.arsinh (g ^ 2 * (q1 + J)) := by
      rw [← Real.sinh_le_sinh, Real.sinh_arsinh, Real.sinh_arsinh]
      gcongr
    exact mul_le_mul_of_nonneg_left hmono (mul_nonneg hα hJ)
  · have hmv : ∃ c ∈ Ioo q1 q2 ∪ {q1},
        agmonPhi α g q2 - agmonPhi α g q1 = α * Real.arsinh (g ^ 2 * c) * (q2 - q1) := by
      by_cases heq : q1 = q2
      · subst heq; exact ⟨q1, Or.inr rfl, by simp⟩
      · have hlt : q1 < q2 := lt_of_le_of_ne hle heq
        obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope (agmonPhi α g)
          (fun x => α * Real.arsinh (g ^ 2 * x)) hlt
          (fun x _ => (agmonPhi_hasDerivAt α hg x).continuousAt.continuousWithinAt)
          (fun x _ => agmonPhi_hasDerivAt α hg x)
        refine ⟨c, Or.inl hc, ?_⟩
        rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hderiv
        exact hderiv.symm
    obtain ⟨c, hc, hce⟩ := hmv
    have hcle : c ≤ q1 + J := by
      have hq2le : q2 ≤ q1 + J := by linarith [(abs_le.mp hdiff).1]
      rcases hc with hc | rfl
      · linarith [hc.2]
      · linarith
    have hc0 : 0 ≤ c := by
      rcases hc with hc | rfl
      · linarith [hc.1]
      · exact hq1
    have hqsub : 0 ≤ q2 - q1 := sub_nonneg.mpr hle
    have hqle : q2 - q1 ≤ J := by linarith [(abs_le.mp hdiff).1]
    have har_nn : 0 ≤ Real.arsinh (g ^ 2 * c) := Real.arsinh_nonneg_iff.mpr (by positivity)
    have har_le : Real.arsinh (g ^ 2 * c) ≤ Real.arsinh (g ^ 2 * (q1 + J)) := by
      rw [← Real.sinh_le_sinh, Real.sinh_arsinh, Real.sinh_arsinh]
      gcongr
    rw [abs_sub_comm, hce, abs_of_nonneg (mul_nonneg (mul_nonneg hα har_nn) hqsub)]
    calc
      α * Real.arsinh (g ^ 2 * c) * (q2 - q1)
          ≤ α * Real.arsinh (g ^ 2 * (q1 + J)) * J :=
        mul_le_mul (mul_le_mul_of_nonneg_left har_le hα) hqle hqsub
          (mul_nonneg hα (har_nn.trans har_le))
      _ = α * J * Real.arsinh (g ^ 2 * (q1 + J)) := by ring

theorem capped_weight_rel_sq_diff_bound {M s : ℕ} (S p : Finset (Fin M))
    (hcard : (S ∩ p).card ≤ s) {α g J : ℝ} (hα : 0 ≤ α) (hg : 0 < g) (hJ : 0 ≤ J)
    (hsmall : (s : ℝ) * α * J / 2 ≤ 1) (b : ℝ) (j j' : Fin M → ℕ)
    (hstep : ∀ e ∈ p, |(j e : ℝ) - (j' e : ℝ)| ≤ J)
    (hout : ∀ e ∉ p, j e = j' e) :
    let w : (Fin M → ℕ) → ℝ := fun k => Real.exp (min b (∑ e ∈ S, agmonPhi α g (k e)))
    (w j - w j') ^ 2 / (w j * w j') ≤
      (s : ℝ) ^ 2 * α ^ 2 * J ^ 2 * g ^ 4 * ∑ e ∈ S ∩ p, ((j e : ℝ) + J) ^ 2 := by
  intro w
  have hw1 : 0 < w j := Real.exp_pos _
  have hw2 : 0 < w j' := Real.exp_pos _
  rw [rel_sq_diff_eq_sinh hw1 hw2]
  simp only [w, Real.log_exp]
  have hcap : |min b (∑ e ∈ S, agmonPhi α g (j e)) - min b (∑ e ∈ S, agmonPhi α g (j' e))| ≤
      |∑ e ∈ S, agmonPhi α g (j e) - ∑ e ∈ S, agmonPhi α g (j' e)| := by
    rw [abs_sub_le_iff]
    constructor
    · by_cases h1 : b ≤ ∑ e ∈ S, agmonPhi α g (j' e)
      · rw [min_eq_left h1]; linarith [min_le_left b (∑ e ∈ S, agmonPhi α g (j e)),
          abs_nonneg (∑ e ∈ S, agmonPhi α g (j e) - ∑ e ∈ S, agmonPhi α g (j' e))]
      · rw [min_eq_right (le_of_not_ge h1)]
        linarith [min_le_right b (∑ e ∈ S, agmonPhi α g (j e)),
          le_abs_self (∑ e ∈ S, agmonPhi α g (j e) - ∑ e ∈ S, agmonPhi α g (j' e))]
    · by_cases h1 : b ≤ ∑ e ∈ S, agmonPhi α g (j e)
      · rw [min_eq_left h1]; linarith [min_le_left b (∑ e ∈ S, agmonPhi α g (j' e)),
          abs_nonneg (∑ e ∈ S, agmonPhi α g (j e) - ∑ e ∈ S, agmonPhi α g (j' e))]
      · rw [min_eq_right (le_of_not_ge h1)]
        linarith [min_le_right b (∑ e ∈ S, agmonPhi α g (j' e)),
          neg_le_abs (∑ e ∈ S, agmonPhi α g (j e) - ∑ e ∈ S, agmonPhi α g (j' e))]
  have hsum_eq : ∑ e ∈ S, agmonPhi α g (j e) - ∑ e ∈ S, agmonPhi α g (j' e) =
      ∑ e ∈ S ∩ p, (agmonPhi α g (j e) - agmonPhi α g (j' e)) := by
    rw [← Finset.sum_sub_distrib]
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro e he hnot
    have hp : e ∉ p := fun h => hnot (Finset.mem_inter.mpr ⟨he, h⟩)
    rw [hout e hp, sub_self]
  by_cases hempty : (S ∩ p).Nonempty
  · obtain ⟨e0, he0, hmax⟩ := Finset.exists_max_image (S ∩ p)
      (fun e => Real.arsinh (g ^ 2 * ((j e : ℝ) + J))) hempty
    set X := Real.arsinh (g ^ 2 * ((j e0 : ℝ) + J))
    have hX0 : 0 ≤ X := Real.arsinh_nonneg_iff.mpr (by positivity)
    have hlog_le : |min b (∑ e ∈ S, agmonPhi α g (j e)) -
        min b (∑ e ∈ S, agmonPhi α g (j' e))| ≤ (s : ℝ) * α * J * X := by
      calc
        _ ≤ |∑ e ∈ S ∩ p, (agmonPhi α g (j e) - agmonPhi α g (j' e))| := by
          rw [← hsum_eq]; exact hcap
        _ ≤ ∑ e ∈ S ∩ p, |agmonPhi α g (j e) - agmonPhi α g (j' e)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ e ∈ S ∩ p, α * J * Real.arsinh (g ^ 2 * ((j e : ℝ) + J)) :=
          Finset.sum_le_sum fun e he => agmonPhi_diff_le hα hg (Nat.cast_nonneg _)
            (Nat.cast_nonneg _) (hstep e (Finset.mem_inter.mp he).2)
        _ ≤ ∑ _e ∈ S ∩ p, α * J * X :=
          Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hmax e he) (mul_nonneg hα hJ)
        _ = ((S ∩ p).card : ℝ) * (α * J * X) := by simp
        _ ≤ (s : ℝ) * (α * J * X) := by
          gcongr
        _ = (s : ℝ) * α * J * X := by ring
    set t := |min b (∑ e ∈ S, agmonPhi α g (j e)) - min b (∑ e ∈ S, agmonPhi α g (j' e))| / 2
    have ht_eq : Real.sinh ((min b (∑ e ∈ S, agmonPhi α g (j e)) -
        min b (∑ e ∈ S, agmonPhi α g (j' e))) / 2) ^ 2 = Real.sinh t ^ 2 := by
      rcases le_total 0 (min b (∑ e ∈ S, agmonPhi α g (j e)) -
          min b (∑ e ∈ S, agmonPhi α g (j' e))) with h | h
      · simp [t, abs_of_nonneg h]
      · simp only [t, abs_of_nonpos h, neg_div, Real.sinh_neg, neg_sq]
    rw [ht_eq]
    have ht0 : 0 ≤ t := by positivity
    have hsinh_mono : Real.sinh t ≤ Real.sinh (((s : ℝ) * α * J / 2) * X) := by
      apply Real.sinh_le_sinh.mpr
      dsimp [t]; linarith
    have hsinh_le := hsinh_mono.trans (sinh_mul_le (by positivity) hsmall hX0)
    rw [Real.sinh_arsinh] at hsinh_le
    have hsq : Real.sinh t ^ 2 ≤ (((s : ℝ) * α * J / 2) * (g ^ 2 * ((j e0 : ℝ) + J))) ^ 2 :=
      pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr ht0) hsinh_le 2
    have hsingle : ((j e0 : ℝ) + J) ^ 2 ≤ ∑ e ∈ S ∩ p, ((j e : ℝ) + J) ^ 2 :=
      Finset.single_le_sum (f := fun e => ((j e : ℝ) + J) ^ 2) (fun _ _ => sq_nonneg _) he0
    calc
      4 * Real.sinh t ^ 2 ≤ 4 * (((s : ℝ) * α * J / 2) * (g ^ 2 * ((j e0 : ℝ) + J))) ^ 2 := by
        linarith
      _ = (s : ℝ) ^ 2 * α ^ 2 * J ^ 2 * g ^ 4 * ((j e0 : ℝ) + J) ^ 2 := by ring
      _ ≤ (s : ℝ) ^ 2 * α ^ 2 * J ^ 2 * g ^ 4 * ∑ e ∈ S ∩ p, ((j e : ℝ) + J) ^ 2 := by
        gcongr
  · rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum_eq
    have heq : ∑ e ∈ S, agmonPhi α g (j e) = ∑ e ∈ S, agmonPhi α g (j' e) :=
      sub_eq_zero.mp hsum_eq
    simp [heq, hempty]

section CasimirShift

theorem casimir_radius_triangle {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A B : Axis N → E →L[ℂ] E) (ξ : E) :
    Real.sqrt (∑ i : Axis N, ‖(A i + B i) ξ‖ ^ 2) ≤
      Real.sqrt (∑ i : Axis N, ‖A i ξ‖ ^ 2) + Real.sqrt (∑ i : Axis N, ‖B i ξ‖ ^ 2) := by
  set a := Real.sqrt (∑ i : Axis N, ‖A i ξ‖ ^ 2)
  set b := Real.sqrt (∑ i : Axis N, ‖B i ξ‖ ^ 2)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = ∑ i : Axis N, ‖A i ξ‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hb2 : b ^ 2 = ∑ i : Axis N, ‖B i ξ‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hcs : ∑ i : Axis N, ‖A i ξ‖ * ‖B i ξ‖ ≤ a * b := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Axis N))
      (fun i => ‖A i ξ‖) (fun i => ‖B i ξ‖)
    rw [← ha2, ← hb2] at hsq
    have hnn : 0 ≤ ∑ i : Axis N, ‖A i ξ‖ * ‖B i ξ‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [mul_nonneg ha0 hb0]
  have hsum : ∑ i : Axis N, ‖(A i + B i) ξ‖ ^ 2 ≤ (a + b) ^ 2 := by
    calc
      ∑ i : Axis N, ‖(A i + B i) ξ‖ ^ 2
          ≤ ∑ i : Axis N, (‖A i ξ‖ + ‖B i ξ‖) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have htri : ‖A i ξ + B i ξ‖ ≤ ‖A i ξ‖ + ‖B i ξ‖ := norm_add_le _ _
        exact pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ = ∑ i : Axis N, (‖A i ξ‖ ^ 2 + 2 * (‖A i ξ‖ * ‖B i ξ‖) + ‖B i ξ‖ ^ 2) := by
        apply Finset.sum_congr rfl; intro i _; ring
      _ = a ^ 2 + 2 * (∑ i : Axis N, ‖A i ξ‖ * ‖B i ξ‖) + b ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ha2, hb2]
      _ ≤ (a + b) ^ 2 := by nlinarith
  rw [← Real.sqrt_sq (add_nonneg ha0 hb0)]
  exact Real.sqrt_le_sqrt hsum

theorem fundamental_casimir_vec_norm {N : ℕ} [Fact (2 ≤ N)] (v : Fin N → ℂ) :
    ∑ i : Axis N, ∑ a : Fin N, ‖((sunLieBasis N i).val.mulVec v) a‖ ^ 2 =
      fundamentalCasimir N * ∑ a : Fin N, ‖v a‖ ^ 2 := by
  have hN : 0 < N := by have h : 2 ≤ N := Fact.out; omega
  have hterm (i : Axis N) :
      (∑ a : Fin N, ‖((sunLieBasis N i).val.mulVec v) a‖ ^ 2 : ℝ) =
        -(∑ a : Fin N, ∑ b : Fin N,
          star (v a) * (((sunLieBasis N i).val * (sunLieBasis N i).val) a b * v b)).re := by
    have hre : (∑ a : Fin N, ‖((sunLieBasis N i).val.mulVec v) a‖ ^ 2 : ℝ) =
        (∑ a : Fin N, star (((sunLieBasis N i).val.mulVec v) a) *
          (((sunLieBasis N i).val.mulVec v) a)).re := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hre]
    have hinner : ∑ a : Fin N, star (((sunLieBasis N i).val.mulVec v) a) *
        (((sunLieBasis N i).val.mulVec v) a) =
        -(∑ a : Fin N, ∑ b : Fin N,
          star (v a) * (((sunLieBasis N i).val * (sunLieBasis N i).val) a b * v b)) := by
      simp_rw [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hskew : ∀ a c : Fin N, star ((sunLieBasis N i).val c a) = -(sunLieBasis N i).val a c := by
        intro a c
        have h := congrFun (congrFun (lie_skew (sunLieBasis N i)) a) c
        simpa [Matrix.conjTranspose_apply] using h
      simp_rw [hskew]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro b _
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro c _
      ring
    rw [hinner, Complex.neg_re]
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib, ← Complex.re_sum, ← Complex.neg_re]
  have hcas : -(∑ i : Axis N, ∑ a : Fin N, ∑ b : Fin N,
      star (v a) * (((sunLieBasis N i).val * (sunLieBasis N i).val) a b * v b)) =
      -(∑ a : Fin N, ∑ b : Fin N, star (v a) * ((casimirMatrix N) a b * v b)) := by
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    unfold casimirMatrix
    simp_rw [Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [hcas, casimir_exact hN]
  have hdiag : -(∑ a : Fin N, ∑ b : Fin N,
      star (v a) * (((((-((N ^ 2 - 1 : ℕ) : ℝ) / (N : ℝ)) : ℝ) : ℂ) • (1 : Mat N)) a b * v b)) =
      ((fundamentalCasimir N : ℝ) : ℂ) * ∑ a : Fin N, star (v a) * v a := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single a]
    · simp [Matrix.smul_apply, fundamentalCasimir]; ring
    · intro b _ hba
      simp [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hba)]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  rw [hdiag, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem casimir_shell_shift_of_reciprocity {μ lam c : ℝ} (_hμ : 0 ≤ μ) (_hlam : 0 ≤ lam)
    (hfwd : Real.sqrt μ ≤ Real.sqrt lam + c) (hrev : Real.sqrt lam ≤ Real.sqrt μ + c) :
    |Real.sqrt μ - Real.sqrt lam| ≤ c := by
  rw [abs_le]
  constructor <;> linarith

end CasimirShift

section ShellConcentration

theorem clm_sum_apply {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (s : Finset ι) (f : ι → E →L[ℂ] F) (x : E) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    rfl

theorem clm_smul_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (c : ℂ) (f : E →L[ℂ] F) (x : E) :
    (c • f) x = c • f x := rfl

theorem clm_real_smul_eq_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℝ) (x : E) : r • x = (r : ℂ) • x := by
  rw [← smul_one_smul ℂ r x, Complex.real_smul, mul_one]

theorem isSelfAdjoint_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) (x y : E) :
    ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT) x y

structure ShellSystem (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M P : ℕ) where
  g : ℝ
  hg0 : 0 < g
  hg1 : g ≤ 1
  kMax : ℕ
  J : ℕ
  supp : Fin P → Finset (Fin M)
  hsupp : ∀ p, (supp p).card ≤ 4
  hdeg : ∀ e, (Finset.univ.filter (fun p => e ∈ supp p)).card ≤ kMax
  shells : Finset (Fin M → ℕ)
  Q : (Fin M → ℕ) → H →L[ℂ] H
  Q_sa : ∀ j, IsSelfAdjoint (Q j)
  Q_idem : ∀ j, Q j * Q j = Q j
  Q_orth : ∀ j j', j ≠ j' → Q j * Q j' = 0
  Q_sum : ∀ v : H, ∑ j ∈ shells, Q j v = v
  T : Fin M → H →L[ℂ] H
  T_sa : ∀ e, IsSelfAdjoint (T e)
  T_diag : ∀ e j, Q j * T e = T e * Q j
  T_lower : ∀ e j (v : H),
    g ^ 2 * (j e : ℝ) ^ 2 * ‖Q j v‖ ^ 2 ≤ (⟪Q j v, T e (Q j v)⟫_ℂ).re
  T_upper : ∀ e j (v : H),
    (⟪Q j v, T e (Q j v)⟫_ℂ).re ≤ g ^ 2 * ((j e : ℝ) + 1) ^ 2 * ‖Q j v‖ ^ 2
  V : Fin P → H →L[ℂ] H
  V_sa : ∀ p, IsSelfAdjoint (V p)
  V_norm : ∀ p, ‖V p‖ ≤ 2
  V_band : ∀ p j j' (v : H), Q j' (V p (Q j v)) ≠ 0 →
    (∀ e ∈ supp p, |(j e : ℝ) - (j' e : ℝ)| ≤ (J : ℝ)) ∧ (∀ e ∉ supp p, j e = j' e)
  E0 : ℝ
  C0 : ℝ
  hC0 : 0 ≤ C0
  A : H →L[ℂ] H
  A_def : ∀ v : H, A v = ∑ e : Fin M, T e v + (g ^ 2)⁻¹ • ∑ p : Fin P, V p v - E0 • v
  freezing : ∀ (S : Finset (Fin M)) (u : H),
    ∑ e ∈ S, (⟪u, T e u⟫_ℂ).re ≤ (⟪u, A u⟫_ℂ).re + C0 * (S.card : ℝ) * ‖u‖ ^ 2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {M P : ℕ}

def ShellSystem.B (sys : ShellSystem H M P) : H →L[ℂ] H :=
  (sys.g ^ 2)⁻¹ • ∑ p : Fin P, sys.V p

def ShellSystem.diagWeight (sys : ShellSystem H M P) (w : (Fin M → ℕ) → ℝ) : H →L[ℂ] H :=
  ∑ j ∈ sys.shells, (w j : ℂ) • sys.Q j

theorem ShellSystem.Q_apply_idem (sys : ShellSystem H M P) (j : Fin M → ℕ) (v : H) :
    sys.Q j (sys.Q j v) = sys.Q j v := by
  have h := congrArg (fun T : H →L[ℂ] H => T v) (sys.Q_idem j)
  exact h

theorem ShellSystem.Q_apply_orth (sys : ShellSystem H M P) {j j' : Fin M → ℕ} (h : j ≠ j')
    (v : H) : sys.Q j (sys.Q j' v) = 0 := by
  have hh := congrArg (fun T : H →L[ℂ] H => T v) (sys.Q_orth j j' h)
  exact hh

theorem ShellSystem.inner_Q_orth (sys : ShellSystem H M P) {j j' : Fin M → ℕ} (h : j ≠ j')
    (u v : H) : ⟪sys.Q j u, sys.Q j' v⟫_ℂ = 0 := by
  rw [isSelfAdjoint_inner (sys.Q_sa j), sys.Q_apply_orth h, inner_zero_right]

theorem ShellSystem.parseval (sys : ShellSystem H M P) (v : H) :
    ∑ j ∈ sys.shells, ‖sys.Q j v‖ ^ 2 = ‖v‖ ^ 2 := by
  have h1 : (‖v‖ ^ 2 : ℝ) = (⟪v, v⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]
    change ‖v‖ ^ 2 = ((‖v‖ : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h1]
  conv_rhs => rw [← sys.Q_sum v]
  rw [sum_inner, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [inner_sum, Finset.sum_eq_single j]
  · rw [inner_self_eq_norm_sq_to_K]
    change ‖sys.Q j v‖ ^ 2 = ((‖sys.Q j v‖ : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  · intro j' _ hne
    exact sys.inner_Q_orth (Ne.symm hne) v v
  · intro hm; exact absurd hj hm

theorem ShellSystem.diagWeight_Q (sys : ShellSystem H M P) (w : (Fin M → ℕ) → ℝ)
    {j : Fin M → ℕ} (hj : j ∈ sys.shells) (v : H) :
    sys.diagWeight w (sys.Q j v) = (w j : ℂ) • sys.Q j v := by
  unfold ShellSystem.diagWeight
  rw [clm_sum_apply, Finset.sum_eq_single j]
  · simp [sys.Q_apply_idem]
  · intro j' _ hne
    simp [sys.Q_apply_orth hne]
  · intro hm; exact absurd hj hm

theorem ShellSystem.diagWeight_sa (sys : ShellSystem H M P) (w : (Fin M → ℕ) → ℝ) :
    IsSelfAdjoint (sys.diagWeight w) := by
  unfold ShellSystem.diagWeight
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪(∑ j ∈ sys.shells, (w j : ℂ) • sys.Q j) u, v⟫_ℂ =
    ⟪u, (∑ j ∈ sys.shells, (w j : ℂ) • sys.Q j) v⟫_ℂ
  simp only [clm_sum_apply, clm_smul_apply, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact isSelfAdjoint_inner (sys.Q_sa j) u v

theorem ShellSystem.diagWeight_norm_sq (sys : ShellSystem H M P) (w : (Fin M → ℕ) → ℝ) (v : H) :
    ‖sys.diagWeight w v‖ ^ 2 = ∑ j ∈ sys.shells, w j ^ 2 * ‖sys.Q j v‖ ^ 2 := by
  rw [← sys.parseval (sys.diagWeight w v)]
  apply Finset.sum_congr rfl
  intro j hj
  have hq : sys.Q j (sys.diagWeight w v) = (w j : ℂ) • sys.Q j v := by
    unfold ShellSystem.diagWeight
    rw [clm_sum_apply, map_sum, Finset.sum_eq_single j]
    · simp [sys.Q_apply_idem]
    · intro j' _ hne
      simp [sys.Q_apply_orth (Ne.symm hne)]
    · intro hm; exact absurd hj hm
  rw [hq, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem ShellSystem.T_inner_sum (sys : ShellSystem H M P) (e : Fin M) (v : H) :
    (⟪v, sys.T e v⟫_ℂ).re = ∑ j ∈ sys.shells, (⟪sys.Q j v, sys.T e (sys.Q j v)⟫_ℂ).re := by
  conv_lhs => rw [← sys.Q_sum v]
  rw [sum_inner, map_sum]
  simp_rw [inner_sum]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  rw [Finset.sum_eq_single j]
  · intro j' _ hne
    have hcomm := congrArg (fun L : H →L[ℂ] H => L v) (sys.T_diag e j')
    change sys.Q j' (sys.T e v) = sys.T e (sys.Q j' v) at hcomm
    rw [← hcomm, isSelfAdjoint_inner (sys.Q_sa j), sys.Q_apply_orth (Ne.symm hne), inner_zero_right]
  · intro hm; exact absurd hj hm

theorem ShellSystem.T_comm_diagWeight (sys : ShellSystem H M P) (e : Fin M) (w : (Fin M → ℕ) → ℝ) :
    sys.diagWeight w * sys.T e = sys.T e * sys.diagWeight w := by
  unfold ShellSystem.diagWeight
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_assoc, mul_smul_comm, sys.T_diag e j]

theorem ShellSystem.weighted_energy_identity (sys : ShellSystem H M P) (w : (Fin M → ℕ) → ℝ)
    (ψ : H) :
    let W := sys.diagWeight w
    let u := W ψ
    (⟪u, sys.A u⟫_ℂ).re = (⟪W (W ψ), sys.A ψ⟫_ℂ).re +
      (1 / 2 : ℝ) * (sys.g ^ 2)⁻¹ * ∑ p : Fin P,
        (2 * ⟪u, sys.V p u⟫_ℂ - ⟪W (W ψ), sys.V p ψ⟫_ℂ - ⟪ψ, sys.V p (W (W ψ))⟫_ℂ).re := by
  intro W u
  have hWsa : ∀ x y : H, ⟪W x, y⟫_ℂ = ⟪x, W y⟫_ℂ :=
    isSelfAdjoint_inner (sys.diagWeight_sa w)
  have hT (e : Fin M) : ⟪u, sys.T e u⟫_ℂ = ⟪W (W ψ), sys.T e ψ⟫_ℂ := by
    have hcomm := congrArg (fun L : H →L[ℂ] H => L ψ) (sys.T_comm_diagWeight e w)
    change W (sys.T e ψ) = sys.T e (W ψ) at hcomm
    dsimp [u]
    rw [← hcomm, ← hWsa]
  have hV (p : Fin P) : (⟪u, sys.V p u⟫_ℂ).re = (⟪W (W ψ), sys.V p ψ⟫_ℂ).re +
      (1 / 2 : ℝ) * (2 * ⟪u, sys.V p u⟫_ℂ - ⟪W (W ψ), sys.V p ψ⟫_ℂ -
        ⟪ψ, sys.V p (W (W ψ))⟫_ℂ).re := by
    have hconj : (⟪ψ, sys.V p (W (W ψ))⟫_ℂ).re = (⟪W (W ψ), sys.V p ψ⟫_ℂ).re := by
      rw [← isSelfAdjoint_inner (sys.V_sa p) ψ (W (W ψ)), ← inner_conj_symm, Complex.conj_re]
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, hconj]
    ring
  have hA_re (x y : H) : (⟪x, sys.A y⟫_ℂ).re =
      (∑ e : Fin M, (⟪x, sys.T e y⟫_ℂ).re) +
        (sys.g ^ 2)⁻¹ * (∑ p : Fin P, (⟪x, sys.V p y⟫_ℂ).re) -
        sys.E0 * (⟪x, y⟫_ℂ).re := by
    rw [sys.A_def y]
    simp only [inner_sub_right, inner_add_right, clm_real_smul_eq_complex, inner_smul_right,
      inner_sum, Complex.sub_re, Complex.add_re, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hu_eq : (⟪u, u⟫_ℂ).re = (⟪W (W ψ), ψ⟫_ℂ).re := by
    dsimp [u]
    rw [← hWsa]
  have hsumV : ∑ p : Fin P, (⟪u, sys.V p u⟫_ℂ).re =
      ∑ p : Fin P, (⟪W (W ψ), sys.V p ψ⟫_ℂ).re +
        (1 / 2 : ℝ) * ∑ p : Fin P,
          (2 * ⟪u, sys.V p u⟫_ℂ - ⟪W (W ψ), sys.V p ψ⟫_ℂ - ⟪ψ, sys.V p (W (W ψ))⟫_ℂ).re := by
    calc
      ∑ p : Fin P, (⟪u, sys.V p u⟫_ℂ).re
          = ∑ p : Fin P, ((⟪W (W ψ), sys.V p ψ⟫_ℂ).re +
              (1 / 2 : ℝ) * (2 * ⟪u, sys.V p u⟫_ℂ - ⟪W (W ψ), sys.V p ψ⟫_ℂ -
                ⟪ψ, sys.V p (W (W ψ))⟫_ℂ).re) := Finset.sum_congr rfl fun p _ => hV p
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hA_re u u, hA_re (W (W ψ)) ψ]
  simp_rw [hT]
  rw [hu_eq, hsumV]
  ring

theorem ShellSystem.double_commutator_term_bound (sys : ShellSystem H M P)
    (w : (Fin M → ℕ) → ℝ) (hw_pos : ∀ j ∈ sys.shells, 0 < w j)
    (p : Fin P) (ψ : H) (R : (Fin M → ℕ) → ℝ)
    (hR : ∀ j ∈ sys.shells, ∀ j' ∈ sys.shells,
      (∀ e ∈ sys.supp p, |(j e : ℝ) - (j' e : ℝ)| ≤ (sys.J : ℝ)) →
      (∀ e ∉ sys.supp p, j e = j' e) →
      (w j - w j') ^ 2 / (w j * w j') ≤ R j) :
    let W := sys.diagWeight w
    let u := W ψ
    |(2 * ⟪u, sys.V p u⟫_ℂ - ⟪W (W ψ), sys.V p ψ⟫_ℂ - ⟪ψ, sys.V p (W (W ψ))⟫_ℂ).re| ≤
      2 * ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ) * ∑ j ∈ sys.shells, R j * ‖sys.Q j u‖ ^ 2 := by
  intro W u
  have hterm_eq : 2 * ⟪u, sys.V p u⟫_ℂ - ⟪W (W ψ), sys.V p ψ⟫_ℂ - ⟪ψ, sys.V p (W (W ψ))⟫_ℂ =
      ∑ j ∈ sys.shells, ∑ j' ∈ sys.shells,
        (-((w j - w j') ^ 2 / (w j * w j') : ℝ) : ℂ) * ⟪sys.Q j' u, sys.V p (sys.Q j u)⟫_ℂ := by
    have hWQ (j : Fin M → ℕ) (hj : j ∈ sys.shells) : sys.Q j u = (w j : ℂ) • sys.Q j ψ := by
      have h1 := sys.diagWeight_Q w hj ψ
      have hcomm : sys.Q j u = W (sys.Q j ψ) := by
        dsimp [u, W, ShellSystem.diagWeight]
        rw [clm_sum_apply, map_sum, clm_sum_apply]
        apply Finset.sum_congr rfl
        intro k _
        change sys.Q j ((w k : ℂ) • sys.Q k ψ) = (w k : ℂ) • sys.Q k (sys.Q j ψ)
        rw [map_smul]
        by_cases hkj : k = j
        · subst hkj; simp [sys.Q_apply_idem]
        · simp [sys.Q_apply_orth hkj, sys.Q_apply_orth (Ne.symm hkj)]
      rw [hcomm, h1]
    have hWWQ (j : Fin M → ℕ) (hj : j ∈ sys.shells) :
        sys.Q j (W (W ψ)) = ((w j ^ 2 : ℝ) : ℂ) • sys.Q j ψ := by
      have h1 : W (sys.Q j u) = (w j : ℂ) • sys.Q j u := sys.diagWeight_Q w hj u
      have hcomm : sys.Q j (W (W ψ)) = W (sys.Q j u) := by
        dsimp [u, W, ShellSystem.diagWeight]
        conv_lhs => rw [clm_sum_apply, map_sum]
        conv_rhs => rw [clm_sum_apply]
        apply Finset.sum_congr rfl
        intro k _
        change sys.Q j ((w k : ℂ) • sys.Q k u) = (w k : ℂ) • sys.Q k (sys.Q j u)
        rw [map_smul]
        by_cases hkj : k = j
        · subst hkj; simp [sys.Q_apply_idem]
        · simp [sys.Q_apply_orth hkj, sys.Q_apply_orth (Ne.symm hkj)]
      rw [hcomm, h1, hWQ j hj, smul_smul, ← Complex.ofReal_mul, ← sq]
    have hexpand (x y : H) : ⟪x, sys.V p y⟫_ℂ =
        ∑ j ∈ sys.shells, ∑ j' ∈ sys.shells, ⟪sys.Q j' x, sys.V p (sys.Q j y)⟫_ℂ := by
      conv_lhs => rw [← sys.Q_sum x, ← sys.Q_sum y]
      rw [map_sum, sum_inner]
      simp_rw [inner_sum]
      rw [Finset.sum_comm]
    rw [hexpand u u, hexpand (W (W ψ)) ψ, hexpand ψ (W (W ψ)), Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j' hj'
    rw [hWQ j hj, hWQ j' hj', hWWQ j hj, hWWQ j' hj']
    simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have h1 : (w j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw_pos j hj).ne'
    have h2 : (w j' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw_pos j' hj').ne'
    push_cast
    field_simp [h1, h2]
    ring
  rw [hterm_eq, Complex.re_sum]
  calc
    |∑ j ∈ sys.shells, (∑ j' ∈ sys.shells,
        (-((w j - w j') ^ 2 / (w j * w j') : ℝ) : ℂ) * ⟪sys.Q j' u, sys.V p (sys.Q j u)⟫_ℂ).re|
        ≤ ∑ j ∈ sys.shells, ∑ j' ∈ sys.shells,
            |((-((w j - w j') ^ 2 / (w j * w j') : ℝ) : ℂ) *
              ⟪sys.Q j' u, sys.V p (sys.Q j u)⟫_ℂ).re| := by
      calc
        _ ≤ ∑ j ∈ sys.shells, |(∑ j' ∈ sys.shells,
              (-((w j - w j') ^ 2 / (w j * w j') : ℝ) : ℂ) *
                ⟪sys.Q j' u, sys.V p (sys.Q j u)⟫_ℂ).re| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := Finset.sum_le_sum fun j _ => by
          rw [Complex.re_sum]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ sys.shells, ∑ j' ∈ sys.shells,
          if (∀ e ∈ sys.supp p, |(j e : ℝ) - (j' e : ℝ)| ≤ (sys.J : ℝ)) ∧
              (∀ e ∉ sys.supp p, j e = j' e) then
            R j * ‖sys.Q j u‖ ^ 2 + R j' * ‖sys.Q j' u‖ ^ 2
          else 0 := by
      apply Finset.sum_le_sum; intro j hj
      apply Finset.sum_le_sum; intro j' hj'
      split_ifs with hband
      · have hcs : |((-((w j - w j') ^ 2 / (w j * w j') : ℝ) : ℂ) *
            ⟪sys.Q j' u, sys.V p (sys.Q j u)⟫_ℂ).re| ≤
            ((w j - w j') ^ 2 / (w j * w j')) * (2 * ‖sys.Q j' u‖ * ‖sys.Q j u‖) := by
          have h1 : |((-((w j - w j') ^ 2 / (w j * w j') : ℝ) : ℂ) *
              ⟪sys.Q j' u, sys.V p (sys.Q j u)⟫_ℂ).re| ≤
              ‖((-((w j - w j') ^ 2 / (w j * w j') : ℝ) : ℂ) *
                ⟪sys.Q j' u, sys.V p (sys.Q j u)⟫_ℂ)‖ := Complex.abs_re_le_norm _
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (div_nonneg (sq_nonneg _) (mul_pos (hw_pos j hj) (hw_pos j' hj')).le)] at h1
          have h2 : ‖⟪sys.Q j' u, sys.V p (sys.Q j u)⟫_ℂ‖ ≤
              2 * ‖sys.Q j' u‖ * ‖sys.Q j u‖ := by
            calc
              ‖⟪sys.Q j' u, sys.V p (sys.Q j u)⟫_ℂ‖ ≤ ‖sys.Q j' u‖ * ‖sys.V p (sys.Q j u)‖ :=
                norm_inner_le_norm _ _
              _ ≤ ‖sys.Q j' u‖ * (‖sys.V p‖ * ‖sys.Q j u‖) :=
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              _ ≤ ‖sys.Q j' u‖ * (2 * ‖sys.Q j u‖) := by
                gcongr; exact sys.V_norm p
              _ = 2 * ‖sys.Q j' u‖ * ‖sys.Q j u‖ := by ring
          exact h1.trans (mul_le_mul_of_nonneg_left h2
            (div_nonneg (sq_nonneg _) (mul_pos (hw_pos j hj) (hw_pos j' hj')).le))
        have hband' : (∀ e ∈ sys.supp p, |(j' e : ℝ) - (j e : ℝ)| ≤ (sys.J : ℝ)) ∧
            (∀ e ∉ sys.supp p, j' e = j e) :=
          ⟨fun e he => by rw [abs_sub_comm]; exact hband.1 e he, fun e he => (hband.2 e he).symm⟩
        have hR1 := hR j hj j' hj' hband.1 hband.2
        have hR2 : (w j - w j') ^ 2 / (w j * w j') ≤ R j' := by
          have hsym : (w j - w j') ^ 2 / (w j * w j') = (w j' - w j) ^ 2 / (w j' * w j) := by
            ring
          rw [hsym]; exact hR j' hj' j hj hband'.1 hband'.2
        have hrel_nn : 0 ≤ (w j - w j') ^ 2 / (w j * w j') :=
          div_nonneg (sq_nonneg _) (mul_pos (hw_pos j hj) (hw_pos j' hj')).le
        have h2ab : 2 * ‖sys.Q j' u‖ * ‖sys.Q j u‖ ≤ ‖sys.Q j u‖ ^ 2 + ‖sys.Q j' u‖ ^ 2 := by
          nlinarith [sq_nonneg (‖sys.Q j u‖ - ‖sys.Q j' u‖)]
        calc
          _ ≤ ((w j - w j') ^ 2 / (w j * w j')) * (‖sys.Q j u‖ ^ 2 + ‖sys.Q j' u‖ ^ 2) :=
            hcs.trans (mul_le_mul_of_nonneg_left h2ab hrel_nn)
          _ = ((w j - w j') ^ 2 / (w j * w j')) * ‖sys.Q j u‖ ^ 2 +
              ((w j - w j') ^ 2 / (w j * w j')) * ‖sys.Q j' u‖ ^ 2 := by ring
          _ ≤ R j * ‖sys.Q j u‖ ^ 2 + R j' * ‖sys.Q j' u‖ ^ 2 := by
            gcongr
      · have hzero : sys.Q j' (sys.V p (sys.Q j u)) = 0 := by
          by_contra hne
          exact hband (sys.V_band p j j' u hne)
        have hin : ⟪sys.Q j' u, sys.V p (sys.Q j u)⟫_ℂ = 0 := by
          rw [isSelfAdjoint_inner (sys.Q_sa j'), hzero, inner_zero_right]
        simp [hin]
    _ ≤ 2 * ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ) * ∑ j ∈ sys.shells, R j * ‖sys.Q j u‖ ^ 2 := by
      have hcard_nbhd (j : Fin M → ℕ) :
          ((sys.shells.filter fun j' =>
            (∀ e ∈ sys.supp p, |(j e : ℝ) - (j' e : ℝ)| ≤ (sys.J : ℝ)) ∧
              (∀ e ∉ sys.supp p, j e = j' e)).card : ℝ) ≤ ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ) := by
        let F := sys.shells.filter fun j' =>
          (∀ e ∈ sys.supp p, |(j e : ℝ) - (j' e : ℝ)| ≤ (sys.J : ℝ)) ∧
            (∀ e ∉ sys.supp p, j e = j' e)
        have hinj : Set.InjOn (fun j' => if h : j' ∈ F then
            (fun e : sys.supp p => (⟨j' e.1 + sys.J - j e.1, by
              have hb := (Finset.mem_filter.mp h).2.1 e.1 e.2
              have habs := abs_le.mp hb
              have h2n : j' e.1 ≤ j e.1 + sys.J := by
                exact_mod_cast (by linarith : (j' e.1 : ℝ) ≤ (j e.1 : ℝ) + (sys.J : ℝ))
              omega⟩ : Fin (2 * sys.J + 1)))
          else fun _ => ⟨0, Nat.zero_lt_succ _⟩) (F : Set (Fin M → ℕ)) := by
          intro j1 hj1 j2 hj2 heq
          have hj1' : j1 ∈ F := hj1
          have hj2' : j2 ∈ F := hj2
          simp only [hj1', hj2', ↓reduceDIte] at heq
          funext e
          by_cases he : e ∈ sys.supp p
          · have h1 := (Finset.mem_filter.mp hj1').2.1 e he
            have h2 := (Finset.mem_filter.mp hj2').2.1 e he
            have h1n : j e ≤ j1 e + sys.J := by
              exact_mod_cast (by linarith [(abs_le.mp h1).2] : (j e : ℝ) ≤ (j1 e : ℝ) + (sys.J : ℝ))
            have h2n : j e ≤ j2 e + sys.J := by
              exact_mod_cast (by linarith [(abs_le.mp h2).2] : (j e : ℝ) ≤ (j2 e : ℝ) + (sys.J : ℝ))
            have hval := congrArg Fin.val (congrFun heq ⟨e, he⟩)
            dsimp at hval
            omega
          · exact ((Finset.mem_filter.mp hj1').2.2 e he).symm.trans
              ((Finset.mem_filter.mp hj2').2.2 e he)
        have hcle : F.card ≤ (2 * sys.J + 1) ^ (sys.supp p).card := by
          have hcard1 := Finset.card_le_card_of_injOn
            (f := fun j' => if h : j' ∈ F then
              (fun e : sys.supp p => (⟨j' e.1 + sys.J - j e.1, by
                have hb := (Finset.mem_filter.mp h).2.1 e.1 e.2
                have h2n : j' e.1 ≤ j e.1 + sys.J := by
                  exact_mod_cast (by linarith [(abs_le.mp hb).1] : (j' e.1 : ℝ) ≤ (j e.1 : ℝ) + (sys.J : ℝ))
                omega⟩ : Fin (2 * sys.J + 1)))
            else fun _ => ⟨0, Nat.zero_lt_succ _⟩)
            (fun _ _ => Finset.mem_univ _) hinj
          simpa [Fintype.card_pi] using hcard1
        have hcle4 : F.card ≤ (2 * sys.J + 1) ^ 4 :=
          hcle.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (sys.hsupp p))
        change (F.card : ℝ) ≤ ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ)
        exact_mod_cast hcle4
      have hsplit : ∑ j ∈ sys.shells, ∑ j' ∈ sys.shells,
          (if (∀ e ∈ sys.supp p, |(j e : ℝ) - (j' e : ℝ)| ≤ (sys.J : ℝ)) ∧
              (∀ e ∉ sys.supp p, j e = j' e) then
            R j * ‖sys.Q j u‖ ^ 2 + R j' * ‖sys.Q j' u‖ ^ 2
          else 0) =
          2 * ∑ j ∈ sys.shells, ∑ j' ∈ sys.shells,
            if (∀ e ∈ sys.supp p, |(j e : ℝ) - (j' e : ℝ)| ≤ (sys.J : ℝ)) ∧
                (∀ e ∉ sys.supp p, j e = j' e) then
              R j * ‖sys.Q j u‖ ^ 2
            else 0 := by
        have h1 : ∀ j j',
            (if (∀ e ∈ sys.supp p, |(j e : ℝ) - (j' e : ℝ)| ≤ (sys.J : ℝ)) ∧
                (∀ e ∉ sys.supp p, j e = j' e) then
              R j * ‖sys.Q j u‖ ^ 2 + R j' * ‖sys.Q j' u‖ ^ 2
            else 0) =
            (if (∀ e ∈ sys.supp p, |(j e : ℝ) - (j' e : ℝ)| ≤ (sys.J : ℝ)) ∧
                (∀ e ∉ sys.supp p, j e = j' e) then R j * ‖sys.Q j u‖ ^ 2 else 0) +
            (if (∀ e ∈ sys.supp p, |(j e : ℝ) - (j' e : ℝ)| ≤ (sys.J : ℝ)) ∧
                (∀ e ∉ sys.supp p, j e = j' e) then R j' * ‖sys.Q j' u‖ ^ 2 else 0) := by
          intro j j'; split_ifs <;> ring
        simp_rw [h1, Finset.sum_add_distrib]
        have hsym : ∑ j ∈ sys.shells, ∑ j' ∈ sys.shells,
            (if (∀ e ∈ sys.supp p, |(j e : ℝ) - (j' e : ℝ)| ≤ (sys.J : ℝ)) ∧
                (∀ e ∉ sys.supp p, j e = j' e) then R j' * ‖sys.Q j' u‖ ^ 2 else 0) =
            ∑ j ∈ sys.shells, ∑ j' ∈ sys.shells,
            (if (∀ e ∈ sys.supp p, |(j e : ℝ) - (j' e : ℝ)| ≤ (sys.J : ℝ)) ∧
                (∀ e ∉ sys.supp p, j e = j' e) then R j * ‖sys.Q j u‖ ^ 2 else 0) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro j' _
          have hiff : ((∀ e ∈ sys.supp p, |(j' e : ℝ) - (j e : ℝ)| ≤ (sys.J : ℝ)) ∧
              (∀ e ∉ sys.supp p, j' e = j e)) ↔
              ((∀ e ∈ sys.supp p, |(j e : ℝ) - (j' e : ℝ)| ≤ (sys.J : ℝ)) ∧
              (∀ e ∉ sys.supp p, j e = j' e)) :=
            ⟨fun ⟨a, b⟩ => ⟨fun e he => by rw [abs_sub_comm]; exact a e he, fun e he => (b e he).symm⟩,
             fun ⟨a, b⟩ => ⟨fun e he => by rw [abs_sub_comm]; exact a e he, fun e he => (b e he).symm⟩⟩
          simp [hiff]
        rw [hsym]; ring
      rw [hsplit, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hRnn : 0 ≤ R j := by
        have hself := hR j hj j hj (fun e _ => by simp) (fun e _ => rfl)
        simpa using hself
      exact mul_le_mul_of_nonneg_right (hcard_nbhd j) (mul_nonneg hRnn (sq_nonneg _))

def ShellSystem.agmonWeight (sys : ShellSystem H M P) (S : Finset (Fin M)) (α b : ℝ) :
    (Fin M → ℕ) → ℝ :=
  fun j => Real.exp (min b (∑ e ∈ S, agmonPhi α sys.g (j e)))

def ShellSystem.agmonAlpha (sys : ShellSystem H M P) : ℝ :=
  min (1 / (2 * ((sys.J : ℝ) + 1)))
    (1 / (8 * ((sys.J : ℝ) + 1) ^ 2 * Real.sqrt ((((sys.kMax : ℝ) + 1) * ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ)) + 1)))

theorem ShellSystem.agmonAlpha_pos (sys : ShellSystem H M P) : 0 < sys.agmonAlpha := by
  unfold ShellSystem.agmonAlpha
  apply lt_min <;> positivity

theorem ShellSystem.agmon_uniform_bound (sys : ShellSystem H M P)
    (Win : Submodule ℂ H) [FiniteDimensional ℂ Win]
    (E : ℝ) (hE : 0 ≤ E)
    (hWin_inv : ∀ ψ ∈ Win, sys.A ψ ∈ Win)
    (hWin_norm : ∀ ψ ∈ Win, ‖sys.A ψ‖ ≤ E * ‖ψ‖)
    (S : Finset (Fin M)) (b : ℝ) :
    let α := sys.agmonAlpha
    let W := sys.diagWeight (sys.agmonWeight S α b)
    let C1 := sys.C0 + 1
    ∀ φ ∈ Win, ‖W φ‖ ≤ Real.sqrt 2 * Real.exp (2 * α * (E + C1 * (S.card : ℝ))) * ‖φ‖ := by
  intro α W C1
  have hα : 0 < α := sys.agmonAlpha_pos
  have hsmall : (4 : ℝ) * α * (sys.J : ℝ) / 2 ≤ 1 := by
    have h1 : α ≤ 1 / (2 * ((sys.J : ℝ) + 1)) := min_le_left _ _
    have hJ : 0 ≤ (sys.J : ℝ) := Nat.cast_nonneg _
    have hmul : 2 * α * ((sys.J : ℝ) + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * ((sys.J : ℝ) + 1))
      field_simp [(by positivity : (2 * ((sys.J : ℝ) + 1)) ≠ 0)] at this
      linarith
    nlinarith
  have hcoeff4 : 32 * ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ) * (sys.kMax : ℝ) * α ^ 2 * ((sys.J : ℝ) + 1) ^ 4 ≤ 1 / 2 := by
    have h2 : α ≤ 1 / (8 * ((sys.J : ℝ) + 1) ^ 2 *
        Real.sqrt ((((sys.kMax : ℝ) + 1) * ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ)) + 1)) := min_le_right _ _
    set D := Real.sqrt ((((sys.kMax : ℝ) + 1) * ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ)) + 1)
    have hDpos : 0 < D := Real.sqrt_pos.mpr (by positivity)
    have hD2 : D ^ 2 = (((sys.kMax : ℝ) + 1) * ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ)) + 1 :=
      Real.sq_sqrt (by positivity)
    have hprod : 8 * ((sys.J : ℝ) + 1) ^ 2 * D * α ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 8 * ((sys.J : ℝ) + 1) ^ 2 * D)
      field_simp [(by positivity : 8 * ((sys.J : ℝ) + 1) ^ 2 * D ≠ 0)] at this
      linarith
    have hsq : 64 * ((sys.J : ℝ) + 1) ^ 4 * D ^ 2 * α ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (by positivity) hprod 2
      linarith
    have hkle : (sys.kMax : ℝ) * ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ) ≤ D ^ 2 := by
      rw [hD2]
      have h4 : (0 : ℝ) ≤ ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ) := by positivity
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hkle
      (by positivity : 0 ≤ 64 * ((sys.J : ℝ) + 1) ^ 4 * α ^ 2)
    linarith
  have hcoeff : 32 * ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ) * (sys.kMax : ℝ) * α ^ 2 * (sys.J : ℝ) ^ 2 ≤ 1 / 2 := by
    have hJ : 0 ≤ (sys.J : ℝ) := Nat.cast_nonneg _
    have hJle : (sys.J : ℝ) ^ 2 ≤ ((sys.J : ℝ) + 1) ^ 4 := by nlinarith [sq_nonneg ((sys.J : ℝ) + 1)]
    have hmul := mul_le_mul_of_nonneg_left hJle
      (by positivity : 0 ≤ 32 * ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ) * (sys.kMax : ℝ) * α ^ 2)
    linarith
  by_cases htriv : ∀ φ ∈ Win, φ = 0
  · intro φ hφ; rw [htriv φ hφ]; simp
  · push Not at htriv
    obtain ⟨φ0, hφ0, hφ0ne⟩ := htriv
    let Sph : Set Win := Metric.sphere (0 : Win) 1
    have hSph_ne : Sph.Nonempty := by
      refine ⟨(‖φ0‖⁻¹ : ℂ) • ⟨φ0, hφ0⟩, ?_⟩
      simp [Sph, norm_smul, norm_inv, hφ0ne]
    have hSph_comp : IsCompact Sph := isCompact_sphere (0 : Win) 1
    have hcont : Continuous (fun v : Win => ‖W v.1‖) :=
      (W.continuous.comp continuous_subtypeVal).norm
    obtain ⟨ψs, hψs_mem, hψs_max⟩ := hSph_comp.exists_isMaxOn hSph_ne hcont.continuousOn
    let ψ : H := ψs.1
    have hψ_Win : ψ ∈ Win := ψs.2
    have hψ_norm : ‖ψ‖ = 1 := by simpa [Sph] using hψs_mem
    have hmax_all : ∀ φ ∈ Win, ‖W φ‖ ≤ ‖W ψ‖ * ‖φ‖ := by
      intro φ hφ
      by_cases h0 : φ = 0
      · subst h0; simp
      · have hn : 0 < ‖φ‖ := norm_pos_iff.mpr h0
        let v : Win := ((‖φ‖⁻¹ : ℝ) : ℂ) • ⟨φ, hφ⟩
        have hv : v ∈ Sph := by
          simp [Sph, v, norm_smul, hn.ne']
        have hm : ‖W v.1‖ ≤ ‖W ψs.1‖ := hψs_max hv
        have hWv : ‖W v.1‖ = ‖W φ‖ / ‖φ‖ := by
          change ‖W (((‖φ‖⁻¹ : ℝ) : ℂ) • φ)‖ = _
          rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
            inv_mul_eq_div]
        rw [hWv, div_le_iff₀ hn] at hm
        exact hm
    let u : H := W ψ
    have hu_le : ∀ φ ∈ Win, ‖W φ‖ ≤ ‖u‖ * ‖φ‖ := hmax_all
    have hfirst : (⟪W (W ψ), sys.A ψ⟫_ℂ).re ≤ E * ‖u‖ ^ 2 := by
      have hWsa := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (sys.diagWeight_sa (sys.agmonWeight S α b))
      have heq : ⟪W (W ψ), sys.A ψ⟫_ℂ = ⟪u, W (sys.A ψ)⟫_ℂ := hWsa (W ψ) (sys.A ψ)
      rw [heq]
      calc
        (⟪u, W (sys.A ψ)⟫_ℂ).re ≤ ‖⟪u, W (sys.A ψ)⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖u‖ * ‖W (sys.A ψ)‖ := norm_inner_le_norm _ _
        _ ≤ ‖u‖ * (‖u‖ * ‖sys.A ψ‖) :=
          mul_le_mul_of_nonneg_left (hu_le (sys.A ψ) (hWin_inv ψ hψ_Win)) (norm_nonneg _)
        _ ≤ ‖u‖ * (‖u‖ * (E * ‖ψ‖)) := by
          gcongr; exact hWin_norm ψ hψ_Win
        _ = E * ‖u‖ ^ 2 := by rw [hψ_norm]; ring
    have hdcomm : |(1 / 2 : ℝ) * (sys.g ^ 2)⁻¹ * ∑ p : Fin P,
        (2 * ⟪u, sys.V p u⟫_ℂ - ⟪W (W ψ), sys.V p ψ⟫_ℂ - ⟪ψ, sys.V p (W (W ψ))⟫_ℂ).re| ≤
        (1 / 2 : ℝ) * ∑ e ∈ S, (⟪u, sys.T e u⟫_ℂ).re + (1 / 2 : ℝ) * (S.card : ℝ) * ‖u‖ ^ 2 := by
      have hp_bound (p : Fin P) :
          |(2 * ⟪u, sys.V p u⟫_ℂ - ⟪W (W ψ), sys.V p ψ⟫_ℂ - ⟪ψ, sys.V p (W (W ψ))⟫_ℂ).re| ≤
          32 * ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ) * α ^ 2 * (sys.J : ℝ) ^ 2 * sys.g ^ 4 *
            ∑ j ∈ sys.shells, (∑ e ∈ S ∩ sys.supp p, ((j e : ℝ) + (sys.J : ℝ)) ^ 2) * ‖sys.Q j u‖ ^ 2 := by
        have hb := sys.double_commutator_term_bound (sys.agmonWeight S α b)
          (fun j _ => Real.exp_pos _) p ψ
          (fun j => 16 * α ^ 2 * (sys.J : ℝ) ^ 2 * sys.g ^ 4 *
            ∑ e ∈ S ∩ sys.supp p, ((j e : ℝ) + (sys.J : ℝ)) ^ 2)
          (fun j _ j' _ hstep hout => by
            have hc : (S ∩ sys.supp p).card ≤ 4 :=
              (Finset.card_le_card Finset.inter_subset_right).trans (sys.hsupp p)
            have hrel := capped_weight_rel_sq_diff_bound S (sys.supp p) hc hα.le sys.hg0
              (Nat.cast_nonneg _) hsmall b j j' hstep hout
            simpa only [ShellSystem.agmonWeight, Nat.cast_ofNat,
              show (4 : ℝ) ^ 2 = 16 by norm_num] using hrel)
        calc
          _ ≤ 2 * ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ) * ∑ j ∈ sys.shells,
                (16 * α ^ 2 * (sys.J : ℝ) ^ 2 * sys.g ^ 4 *
                  ∑ e ∈ S ∩ sys.supp p, ((j e : ℝ) + (sys.J : ℝ)) ^ 2) * ‖sys.Q j u‖ ^ 2 := hb
          _ = 32 * ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ) * α ^ 2 * (sys.J : ℝ) ^ 2 * sys.g ^ 4 *
                ∑ j ∈ sys.shells,
                  (∑ e ∈ S ∩ sys.supp p, ((j e : ℝ) + (sys.J : ℝ)) ^ 2) * ‖sys.Q j u‖ ^ 2 := by
            simp_rw [mul_assoc, ← Finset.mul_sum]; ring
      have hsum_p : ∑ p : Fin P,
          ∑ j ∈ sys.shells, (∑ e ∈ S ∩ sys.supp p, ((j e : ℝ) + (sys.J : ℝ)) ^ 2) * ‖sys.Q j u‖ ^ 2 ≤
          (sys.kMax : ℝ) * ∑ e ∈ S,
            ∑ j ∈ sys.shells, ((j e : ℝ) + (sys.J : ℝ)) ^ 2 * ‖sys.Q j u‖ ^ 2 := by
        have hrew (p : Fin P) :
            ∑ j ∈ sys.shells, (∑ e ∈ S ∩ sys.supp p, ((j e : ℝ) + (sys.J : ℝ)) ^ 2) * ‖sys.Q j u‖ ^ 2 =
            ∑ e ∈ S, if e ∈ sys.supp p then
              ∑ j ∈ sys.shells, ((j e : ℝ) + (sys.J : ℝ)) ^ 2 * ‖sys.Q j u‖ ^ 2 else 0 := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          rw [← Finset.sum_filter]
          apply Finset.sum_congr
          · ext e; simp
          · intro _ _; rfl
        simp_rw [hrew]
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro e _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hdeg_e : ((Finset.univ.filter fun p : Fin P => e ∈ sys.supp p).card : ℝ) ≤ (sys.kMax : ℝ) := by
          exact_mod_cast sys.hdeg e
        exact mul_le_mul_of_nonneg_right hdeg_e
          (Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have hquad (e : Fin M) :
          sys.g ^ 2 * ∑ j ∈ sys.shells, ((j e : ℝ) + (sys.J : ℝ)) ^ 2 * ‖sys.Q j u‖ ^ 2 ≤
          2 * (⟪u, sys.T e u⟫_ℂ).re + 2 * sys.g ^ 2 * (sys.J : ℝ) ^ 2 * ‖u‖ ^ 2 := by
        rw [sys.T_inner_sum e u, ← sys.parseval u, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro j _
        have hsq : ((j e : ℝ) + (sys.J : ℝ)) ^ 2 ≤ 2 * (j e : ℝ) ^ 2 + 2 * (sys.J : ℝ) ^ 2 := by
          nlinarith [sq_nonneg ((j e : ℝ) - (sys.J : ℝ))]
        have hTl := sys.T_lower e j u
        have hg2 : 0 ≤ sys.g ^ 2 := sq_nonneg _
        have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hg2 (sq_nonneg ‖sys.Q j u‖))
        linarith
      have habs : |(1 / 2 : ℝ) * (sys.g ^ 2)⁻¹ * ∑ p : Fin P,
          (2 * ⟪u, sys.V p u⟫_ℂ - ⟪W (W ψ), sys.V p ψ⟫_ℂ - ⟪ψ, sys.V p (W (W ψ))⟫_ℂ).re| ≤
          (1 / 2 : ℝ) * (sys.g ^ 2)⁻¹ * ∑ p : Fin P,
            |(2 * ⟪u, sys.V p u⟫_ℂ - ⟪W (W ψ), sys.V p ψ⟫_ℂ - ⟪ψ, sys.V p (W (W ψ))⟫_ℂ).re| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      have hmain : (1 / 2 : ℝ) * (sys.g ^ 2)⁻¹ * ∑ p : Fin P,
          |(2 * ⟪u, sys.V p u⟫_ℂ - ⟪W (W ψ), sys.V p ψ⟫_ℂ - ⟪ψ, sys.V p (W (W ψ))⟫_ℂ).re| ≤
          (16 * ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ) * (sys.kMax : ℝ) * α ^ 2 * (sys.J : ℝ) ^ 2) *
            (2 * ∑ e ∈ S, (⟪u, sys.T e u⟫_ℂ).re +
              2 * sys.g ^ 2 * (sys.J : ℝ) ^ 2 * (S.card : ℝ) * ‖u‖ ^ 2) := by
        have h1 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hp_bound p
        rw [← Finset.mul_sum] at h1
        have h2 := mul_le_mul_of_nonneg_left hsum_p
          (by positivity : 0 ≤ 32 * ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ) * α ^ 2 * (sys.J : ℝ) ^ 2 * sys.g ^ 4)
        have h3 : (1 / 2 : ℝ) * (sys.g ^ 2)⁻¹ *
            (32 * ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ) * α ^ 2 * (sys.J : ℝ) ^ 2 * sys.g ^ 4 *
              ((sys.kMax : ℝ) * ∑ e ∈ S,
                ∑ j ∈ sys.shells, ((j e : ℝ) + (sys.J : ℝ)) ^ 2 * ‖sys.Q j u‖ ^ 2)) =
            (16 * ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ) * (sys.kMax : ℝ) * α ^ 2 * (sys.J : ℝ) ^ 2) *
              ∑ e ∈ S, sys.g ^ 2 * ∑ j ∈ sys.shells, ((j e : ℝ) + (sys.J : ℝ)) ^ 2 * ‖sys.Q j u‖ ^ 2 := by
          rw [← Finset.mul_sum]
          have hg2 : sys.g ^ 2 ≠ 0 := pow_ne_zero 2 sys.hg0.ne'
          field_simp [hg2]; ring
        have h4 : ∑ e ∈ S, sys.g ^ 2 * ∑ j ∈ sys.shells, ((j e : ℝ) + (sys.J : ℝ)) ^ 2 * ‖sys.Q j u‖ ^ 2 ≤
            2 * ∑ e ∈ S, (⟪u, sys.T e u⟫_ℂ).re +
              2 * sys.g ^ 2 * (sys.J : ℝ) ^ 2 * (S.card : ℝ) * ‖u‖ ^ 2 := by
          calc
            _ ≤ ∑ e ∈ S, (2 * (⟪u, sys.T e u⟫_ℂ).re + 2 * sys.g ^ 2 * (sys.J : ℝ) ^ 2 * ‖u‖ ^ 2) :=
              Finset.sum_le_sum fun e _ => hquad e
            _ = _ := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
        calc
          _ ≤ (1 / 2 : ℝ) * (sys.g ^ 2)⁻¹ *
                (32 * ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ) * α ^ 2 * (sys.J : ℝ) ^ 2 * sys.g ^ 4 *
                  ((sys.kMax : ℝ) * ∑ e ∈ S,
                    ∑ j ∈ sys.shells, ((j e : ℝ) + (sys.J : ℝ)) ^ 2 * ‖sys.Q j u‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
          _ = _ := h3
          _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
      have hJ2g2 : 32 * ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ) * (sys.kMax : ℝ) * α ^ 2 * (sys.J : ℝ) ^ 2 *
          (sys.g ^ 2 * (sys.J : ℝ) ^ 2) ≤ 1 / 2 := by
        have hg2le : sys.g ^ 2 ≤ 1 := by nlinarith [sys.hg0, sys.hg1]
        have hJ_nn : 0 ≤ (sys.J : ℝ) := Nat.cast_nonneg _
        have hJ4le : (sys.J : ℝ) ^ 4 ≤ ((sys.J : ℝ) + 1) ^ 4 :=
          pow_le_pow_left₀ hJ_nn (by linarith) 4
        have hgJ4 : (sys.J : ℝ) ^ 2 * (sys.g ^ 2 * (sys.J : ℝ) ^ 2) ≤ ((sys.J : ℝ) + 1) ^ 4 := by
          have h1 : sys.g ^ 2 * (sys.J : ℝ) ^ 4 ≤ 1 * (sys.J : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_right hg2le (pow_nonneg hJ_nn 4)
          linarith
        have hmul := mul_le_mul_of_nonneg_left hgJ4
          (by positivity : 0 ≤ 32 * ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ) * (sys.kMax : ℝ) * α ^ 2)
        linarith
      have hTnn : 0 ≤ ∑ e ∈ S, (⟪u, sys.T e u⟫_ℂ).re := by
        apply Finset.sum_nonneg
        intro e _
        rw [sys.T_inner_sum e u]
        exact Finset.sum_nonneg fun j _ =>
          (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)).trans (sys.T_lower e j u)
      have hmid : (16 * ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ) * (sys.kMax : ℝ) * α ^ 2 * (sys.J : ℝ) ^ 2) *
          (2 * ∑ e ∈ S, (⟪u, sys.T e u⟫_ℂ).re +
            2 * sys.g ^ 2 * (sys.J : ℝ) ^ 2 * (S.card : ℝ) * ‖u‖ ^ 2) ≤
          (1 / 2 : ℝ) * ∑ e ∈ S, (⟪u, sys.T e u⟫_ℂ).re + (1 / 2 : ℝ) * (S.card : ℝ) * ‖u‖ ^ 2 := by
        have hrew : (16 * ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ) * (sys.kMax : ℝ) * α ^ 2 * (sys.J : ℝ) ^ 2) *
            (2 * ∑ e ∈ S, (⟪u, sys.T e u⟫_ℂ).re +
              2 * sys.g ^ 2 * (sys.J : ℝ) ^ 2 * (S.card : ℝ) * ‖u‖ ^ 2) =
            (32 * ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ) * (sys.kMax : ℝ) * α ^ 2 * (sys.J : ℝ) ^ 2) *
              ∑ e ∈ S, (⟪u, sys.T e u⟫_ℂ).re +
            (32 * ((2 * sys.J + 1 : ℕ) ^ 4 : ℝ) * (sys.kMax : ℝ) * α ^ 2 * (sys.J : ℝ) ^ 2 *
              (sys.g ^ 2 * (sys.J : ℝ) ^ 2)) * ((S.card : ℝ) * ‖u‖ ^ 2) := by ring
        rw [hrew]
        have h1 := mul_le_mul_of_nonneg_right hcoeff hTnn
        have h2 := mul_le_mul_of_nonneg_right hJ2g2 (by positivity : 0 ≤ (S.card : ℝ) * ‖u‖ ^ 2)
        linarith
      exact habs.trans (hmain.trans hmid)
    have hwid := sys.weighted_energy_identity (sys.agmonWeight S α b) ψ
    have hfroz := sys.freezing S u
    have hkin_u : (1 / 2 : ℝ) * ∑ e ∈ S, (⟪u, sys.T e u⟫_ℂ).re ≤
        (E + C1 * (S.card : ℝ)) * ‖u‖ ^ 2 := by
      have hd := (abs_le.mp hdcomm).2
      dsimp [C1]
      have hSc : (0 : ℝ) ≤ (S.card : ℝ) * ‖u‖ ^ 2 := by positivity
      linarith
    set Kthr := 4 * (E + C1 * (S.card : ℝ))
    let Good := sys.shells.filter fun j => ∑ e ∈ S, sys.g ^ 2 * (j e : ℝ) ^ 2 ≤ Kthr
    let Bad := sys.shells.filter fun j => Kthr < ∑ e ∈ S, sys.g ^ 2 * (j e : ℝ) ^ 2
    have hbad : Kthr * ∑ j ∈ Bad, ‖sys.Q j u‖ ^ 2 ≤ 2 * (E + C1 * (S.card : ℝ)) * ‖u‖ ^ 2 := by
      calc
        Kthr * ∑ j ∈ Bad, ‖sys.Q j u‖ ^ 2
            = ∑ j ∈ Bad, Kthr * ‖sys.Q j u‖ ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ j ∈ Bad, (∑ e ∈ S, sys.g ^ 2 * (j e : ℝ) ^ 2) * ‖sys.Q j u‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hj).2.le (sq_nonneg _)
        _ ≤ ∑ j ∈ sys.shells, (∑ e ∈ S, sys.g ^ 2 * (j e : ℝ) ^ 2) * ‖sys.Q j u‖ ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro j _ _; exact mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (sq_nonneg _)
        _ = ∑ e ∈ S, ∑ j ∈ sys.shells, sys.g ^ 2 * (j e : ℝ) ^ 2 * ‖sys.Q j u‖ ^ 2 := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        _ ≤ ∑ e ∈ S, ∑ j ∈ sys.shells, (⟪sys.Q j u, sys.T e (sys.Q j u)⟫_ℂ).re :=
          Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun j _ => sys.T_lower e j u
        _ = ∑ e ∈ S, (⟪u, sys.T e u⟫_ℂ).re := by
          apply Finset.sum_congr rfl; intro e _; exact (sys.T_inner_sum e u).symm
        _ ≤ 2 * (E + C1 * (S.card : ℝ)) * ‖u‖ ^ 2 := by linarith
    have hpart : ∑ j ∈ Good, ‖sys.Q j u‖ ^ 2 + ∑ j ∈ Bad, ‖sys.Q j u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← sys.parseval u]
      have hbad_eq : Bad = sys.shells.filter fun j => ¬(∑ e ∈ S, sys.g ^ 2 * (j e : ℝ) ^ 2 ≤ Kthr) := by
        ext j; simp [Bad, not_le]
      rw [hbad_eq]
      exact Finset.sum_filter_add_sum_filter_not sys.shells _ _
    have hhalf : (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ ∑ j ∈ Good, ‖sys.Q j u‖ ^ 2 := by
      by_cases hK : Kthr = 0
      · have hE0 : E + C1 * (S.card : ℝ) = 0 := by dsimp [Kthr] at hK; linarith
        have hBad0 : ∀ j ∈ Bad, ‖sys.Q j u‖ ^ 2 = 0 := by
          intro j hj
          have hpos : 0 < ∑ e ∈ S, sys.g ^ 2 * (j e : ℝ) ^ 2 := by
            have := (Finset.mem_filter.mp hj).2; linarith
          have hle : (∑ e ∈ S, sys.g ^ 2 * (j e : ℝ) ^ 2) * ‖sys.Q j u‖ ^ 2 ≤ 0 := by
            have hT0 : ∑ e ∈ S, (⟪u, sys.T e u⟫_ℂ).re ≤ 0 := by
              rw [hE0, zero_mul] at hkin_u; linarith
            have hs1 : (∑ e ∈ S, sys.g ^ 2 * (j e : ℝ) ^ 2) * ‖sys.Q j u‖ ^ 2 ≤
                ∑ j' ∈ sys.shells, (∑ e ∈ S, sys.g ^ 2 * (j' e : ℝ) ^ 2) * ‖sys.Q j' u‖ ^ 2 :=
              Finset.single_le_sum
                (f := fun j' => (∑ e ∈ S, sys.g ^ 2 * (j' e : ℝ) ^ 2) * ‖sys.Q j' u‖ ^ 2)
                (fun j' _ => mul_nonneg
                  (Finset.sum_nonneg fun _ _ => by positivity) (sq_nonneg _))
                (Finset.filter_subset _ _ hj)
            have hs2 : ∑ j' ∈ sys.shells, (∑ e ∈ S, sys.g ^ 2 * (j' e : ℝ) ^ 2) * ‖sys.Q j' u‖ ^ 2 ≤
                ∑ e ∈ S, (⟪u, sys.T e u⟫_ℂ).re := by
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_le_sum fun e _ => ?_
              rw [sys.T_inner_sum e u]
              exact Finset.sum_le_sum fun j' _ => sys.T_lower e j' u
            linarith
          nlinarith [sq_nonneg ‖sys.Q j u‖]
        have hsumBad : ∑ j ∈ Bad, ‖sys.Q j u‖ ^ 2 = 0 := Finset.sum_eq_zero hBad0
        linarith [sq_nonneg ‖u‖]
      · have hKpos : 0 < Kthr := by
          have hnn : 0 ≤ Kthr := by dsimp [Kthr, C1]; have := sys.hC0; positivity
          exact lt_of_le_of_ne hnn (Ne.symm hK)
        have hbad_half : ∑ j ∈ Bad, ‖sys.Q j u‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
          have : Kthr * (∑ j ∈ Bad, ‖sys.Q j u‖ ^ 2) ≤ Kthr * ((1 / 2 : ℝ) * ‖u‖ ^ 2) := by
            dsimp [Kthr] at hbad ⊢; linarith
          exact le_of_mul_le_mul_left this hKpos
        linarith
    have hgood_bound : ∑ j ∈ Good, ‖sys.Q j u‖ ^ 2 ≤
        Real.exp (4 * α * (E + C1 * (S.card : ℝ))) := by
      have hterm (j : Fin M → ℕ) (hj : j ∈ Good) :
          ‖sys.Q j u‖ ^ 2 ≤ Real.exp (4 * α * (E + C1 * (S.card : ℝ))) * ‖sys.Q j ψ‖ ^ 2 := by
        have hj_sh : j ∈ sys.shells := (Finset.mem_filter.mp hj).1
        have hsum_le : ∑ e ∈ S, sys.g ^ 2 * (j e : ℝ) ^ 2 ≤ Kthr := (Finset.mem_filter.mp hj).2
        have hq : sys.Q j u = (sys.agmonWeight S α b j : ℂ) • sys.Q j ψ := by
          have h1 := sys.diagWeight_Q (sys.agmonWeight S α b) hj_sh ψ
          have hcomm : sys.Q j u = W (sys.Q j ψ) := by
            dsimp [u, W, ShellSystem.diagWeight]
            rw [clm_sum_apply, map_sum, clm_sum_apply]
            apply Finset.sum_congr rfl
            intro k _
            change sys.Q j ((sys.agmonWeight S α b k : ℂ) • sys.Q k ψ) =
              (sys.agmonWeight S α b k : ℂ) • sys.Q k (sys.Q j ψ)
            rw [map_smul]
            by_cases hkj : k = j
            · subst hkj; simp [sys.Q_apply_idem]
            · simp [sys.Q_apply_orth hkj, sys.Q_apply_orth (Ne.symm hkj)]
          rw [hcomm, h1]
        rw [hq, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        have hw_le : sys.agmonWeight S α b j ^ 2 ≤ Real.exp (4 * α * (E + C1 * (S.card : ℝ))) := by
          unfold ShellSystem.agmonWeight
          rw [← Real.exp_natCast_mul]
          apply Real.exp_le_exp.mpr
          have hphi : ∑ e ∈ S, agmonPhi α sys.g (j e) ≤ 2 * α * (E + C1 * (S.card : ℝ)) := by
            have h1 : ∀ e ∈ S, agmonPhi α sys.g (j e) ≤ (α / 2) * (sys.g ^ 2 * (j e : ℝ) ^ 2) := by
              intro e _
              unfold agmonPhi
              have hF := agmonF_le_half_sq (show 0 ≤ sys.g ^ 2 * (j e : ℝ) by positivity)
              have hg2 : sys.g ^ 2 ≠ 0 := pow_ne_zero 2 sys.hg0.ne'
              calc
                α * (sys.g ^ 2)⁻¹ * agmonF (sys.g ^ 2 * (j e : ℝ))
                    ≤ α * (sys.g ^ 2)⁻¹ * ((sys.g ^ 2 * (j e : ℝ)) ^ 2 / 2) :=
                  mul_le_mul_of_nonneg_left hF (by positivity)
                _ = (α / 2) * (sys.g ^ 2 * (j e : ℝ) ^ 2) := by field_simp [hg2]
            calc
              ∑ e ∈ S, agmonPhi α sys.g (j e)
                  ≤ ∑ e ∈ S, (α / 2) * (sys.g ^ 2 * (j e : ℝ) ^ 2) := Finset.sum_le_sum h1
              _ = (α / 2) * ∑ e ∈ S, sys.g ^ 2 * (j e : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
              _ ≤ (α / 2) * Kthr := mul_le_mul_of_nonneg_left hsum_le (by positivity)
              _ = 2 * α * (E + C1 * (S.card : ℝ)) := by dsimp [Kthr]; ring
          have hm := min_le_right b (∑ e ∈ S, agmonPhi α sys.g (j e))
          push_cast; linarith
        exact mul_le_mul_of_nonneg_right hw_le (sq_nonneg _)
      calc
        ∑ j ∈ Good, ‖sys.Q j u‖ ^ 2
            ≤ ∑ j ∈ Good, Real.exp (4 * α * (E + C1 * (S.card : ℝ))) * ‖sys.Q j ψ‖ ^ 2 :=
          Finset.sum_le_sum hterm
        _ = Real.exp (4 * α * (E + C1 * (S.card : ℝ))) * ∑ j ∈ Good, ‖sys.Q j ψ‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
        _ ≤ Real.exp (4 * α * (E + C1 * (S.card : ℝ))) * ∑ j ∈ sys.shells, ‖sys.Q j ψ‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => sq_nonneg _)
        _ = Real.exp (4 * α * (E + C1 * (S.card : ℝ))) := by
          rw [sys.parseval ψ, hψ_norm, one_pow, mul_one]
    have hu_bound : ‖u‖ ≤ Real.sqrt 2 * Real.exp (2 * α * (E + C1 * (S.card : ℝ))) := by
      have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt 2 * Real.exp (2 * α * (E + C1 * (S.card : ℝ)))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_natCast_mul]
        have hmul : ((2 : ℕ) : ℝ) * (2 * α * (E + C1 * (S.card : ℝ))) =
            4 * α * (E + C1 * (S.card : ℝ)) := by push_cast; ring
        rw [hmul]
        linarith
      nlinarith [norm_nonneg u,
        mul_nonneg (Real.sqrt_nonneg 2) (Real.exp_pos (2 * α * (E + C1 * (S.card : ℝ)))).le]
    intro φ hφ
    exact (hu_le φ hφ).trans (mul_le_mul_of_nonneg_right hu_bound (norm_nonneg φ))

theorem ShellSystem.joint_electric_tail (sys : ShellSystem H M P)
    (Win : Submodule ℂ H) [FiniteDimensional ℂ Win]
    (E : ℝ) (hE : 0 ≤ E)
    (hWin_inv : ∀ ψ ∈ Win, sys.A ψ ∈ Win)
    (hWin_norm : ∀ ψ ∈ Win, ‖sys.A ψ‖ ≤ E * ‖ψ‖)
    (S : Finset (Fin M)) (R : Fin M → ℝ) (φ : H) (hφ : φ ∈ Win) :
    let α := sys.agmonAlpha
    let C1 := sys.C0 + 1
    let Event := sys.shells.filter fun j => ∀ e ∈ S, R e < sys.g * ((j e : ℝ) + 1)
    Real.sqrt (∑ j ∈ Event, ‖sys.Q j φ‖ ^ 2) ≤
      Real.sqrt 2 *
        Real.exp (2 * α * (E + C1 * (S.card : ℝ)) -
          α * ∑ e ∈ S, (sys.g ^ 2)⁻¹ * agmonF (sys.g * max (R e - sys.g) 0)) * ‖φ‖ := by
  intro α C1 Event
  set b := α * ∑ e ∈ S, (sys.g ^ 2)⁻¹ * agmonF (sys.g * max (R e - sys.g) 0)
  have hbound := sys.agmon_uniform_bound Win E hE hWin_inv hWin_norm S b φ hφ
  have hnorm_sq := sys.diagWeight_norm_sq (sys.agmonWeight S α b) φ
  have hα : 0 < α := sys.agmonAlpha_pos
  have hevent_w : ∀ j ∈ Event, b ≤ ∑ e ∈ S, agmonPhi α sys.g (j e) := by
    intro j hj
    have hgt := (Finset.mem_filter.mp hj).2
    dsimp [b]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    unfold agmonPhi
    have hje : sys.g * max (R e - sys.g) 0 ≤ sys.g ^ 2 * (j e : ℝ) := by
      have h1 : max (R e - sys.g) 0 ≤ sys.g * (j e : ℝ) :=
        max_le (by linarith [hgt e he]) (mul_nonneg sys.hg0.le (Nat.cast_nonneg _))
      have := mul_le_mul_of_nonneg_left h1 sys.hg0.le
      linarith
    have hF := agmonF_mono (mul_nonneg sys.hg0.le (le_max_right _ _))
      (mul_nonneg (sq_nonneg sys.g) (Nat.cast_nonneg _)) hje
    have hnn : 0 ≤ α * (sys.g ^ 2)⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_left hF hnn
    linarith
  have hsum_le : Real.exp (2 * b) * ∑ j ∈ Event, ‖sys.Q j φ‖ ^ 2 ≤
      ‖sys.diagWeight (sys.agmonWeight S α b) φ‖ ^ 2 := by
    rw [hnorm_sq, Finset.mul_sum]
    calc
      ∑ j ∈ Event, Real.exp (2 * b) * ‖sys.Q j φ‖ ^ 2
          ≤ ∑ j ∈ Event, sys.agmonWeight S α b j ^ 2 * ‖sys.Q j φ‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        unfold ShellSystem.agmonWeight
        rw [min_eq_left (hevent_w j hj), ← Real.exp_natCast_mul]
        simp
      _ ≤ ∑ j ∈ sys.shells, sys.agmonWeight S α b j ^ 2 * ‖sys.Q j φ‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hsq : ∑ j ∈ Event, ‖sys.Q j φ‖ ^ 2 ≤
      (Real.sqrt 2 * Real.exp (2 * α * (E + C1 * (S.card : ℝ)) - b) * ‖φ‖) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
    have h2 : Real.exp (2 * b) * ∑ j ∈ Event, ‖sys.Q j φ‖ ^ 2 ≤
        (Real.sqrt 2 * Real.exp (2 * α * (E + C1 * (S.card : ℝ))) * ‖φ‖) ^ 2 :=
      hsum_le.trans h1
    have h3 : (Real.sqrt 2 * Real.exp (2 * α * (E + C1 * (S.card : ℝ)) - b) * ‖φ‖) ^ 2 *
        Real.exp (2 * b) =
        (Real.sqrt 2 * Real.exp (2 * α * (E + C1 * (S.card : ℝ))) * ‖φ‖) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      have hmul : Real.exp (((2 : ℕ) : ℝ) * (2 * α * (E + C1 * (S.card : ℝ)) - b)) * Real.exp (2 * b) =
          Real.exp (((2 : ℕ) : ℝ) * (2 * α * (E + C1 * (S.card : ℝ)))) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      linear_combination (Real.sqrt 2 ^ 2 * ‖φ‖ ^ 2) * hmul
    have hpos : 0 < Real.exp (2 * b) := Real.exp_pos _
    nlinarith
  have hrh : 0 ≤ Real.sqrt 2 * Real.exp (2 * α * (E + C1 * (S.card : ℝ)) - b) * ‖φ‖ := by
    positivity
  rw [← Real.sqrt_sq hrh]
  exact Real.sqrt_le_sqrt hsq

private theorem inner_self_re_eq (v : H) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
  have h : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  rw [h, Complex.ofReal_re]

private theorem selfAdjoint_norm_le_of_quad_abs {B : H →L[ℂ] H}
    (hB : IsSelfAdjoint B) {L : ℝ} (hL : 0 ≤ L)
    (hquad : ∀ v : H, |(⟪v, B v⟫_ℂ).re| ≤ L * ‖v‖ ^ 2) (y : H) :
    ‖B y‖ ≤ L * ‖y‖ := by
  by_cases hBy : B y = 0
  · rw [hBy, norm_zero]; exact mul_nonneg hL (norm_nonneg y)
  · have hBy_pos : 0 < ‖B y‖ := norm_pos_iff.mpr hBy
    have hy_ne : y ≠ 0 := by
      intro hy0; subst hy0; exact hBy (map_zero B)
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
    let c : ℝ := ‖y‖ / ‖B y‖
    have hc_pos : 0 < c := div_pos hy_pos hBy_pos
    let x : H := (c : ℂ) • B y
    have hx_norm : ‖x‖ = ‖y‖ := by
      dsimp only [x]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
      dsimp only [c]
      exact div_mul_cancel₀ _ hBy_pos.ne'
    have hpol : 4 * (⟪x, B y⟫_ℂ).re =
        (⟪x + y, B (x + y)⟫_ℂ).re - (⟪x - y, B (x - y)⟫_ℂ).re := by
      have hsym : ⟪y, B x⟫_ℂ = starRingEnd ℂ (⟪x, B y⟫_ℂ) := by
        rw [← isSelfAdjoint_inner hB y x, inner_conj_symm]
      have hre_sym : (⟪y, B x⟫_ℂ).re = (⟪x, B y⟫_ℂ).re := by
        rw [hsym, Complex.conj_re]
      have h1 : (⟪x + y, B (x + y)⟫_ℂ).re =
          (⟪x, B x⟫_ℂ).re + (⟪x, B y⟫_ℂ).re + (⟪y, B x⟫_ℂ).re + (⟪y, B y⟫_ℂ).re := by
        simp only [map_add, inner_add_left, inner_add_right, Complex.add_re]; ring
      have h2 : (⟪x - y, B (x - y)⟫_ℂ).re =
          (⟪x, B x⟫_ℂ).re - (⟪x, B y⟫_ℂ).re - (⟪y, B x⟫_ℂ).re + (⟪y, B y⟫_ℂ).re := by
        simp only [map_sub, inner_sub_left, inner_sub_right, Complex.sub_re]; ring
      linarith
    have hinner_xy : (⟪x, B y⟫_ℂ).re = ‖y‖ * ‖B y‖ := by
      dsimp only [x]
      rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, inner_self_re_eq]
      dsimp only [c]
      field_simp [hBy_pos.ne']
    have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have h := parallelogram_law_with_norm ℂ x y
      linarith
    have hb1 := (abs_le.mp (hquad (x + y))).2
    have hb2 := (abs_le.mp (hquad (x - y))).1
    have h4 : 4 * (‖y‖ * ‖B y‖) ≤ 4 * (L * ‖y‖ ^ 2) := by
      rw [← hinner_xy, hpol]
      calc
        (⟪x + y, B (x + y)⟫_ℂ).re - (⟪x - y, B (x - y)⟫_ℂ).re
            ≤ L * ‖x + y‖ ^ 2 + L * ‖x - y‖ ^ 2 := by linarith
        _ = L * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) := by ring
        _ = L * (2 * (‖y‖ ^ 2 + ‖y‖ ^ 2)) := by rw [hpar, hx_norm]
        _ = 4 * (L * ‖y‖ ^ 2) := by ring
    have hdiv : ‖y‖ * ‖B y‖ ≤ ‖y‖ * (L * ‖y‖) := by linarith
    exact le_of_mul_le_mul_left hdiv hy_pos

private theorem agmonF_half_ge_quarter {q : ℝ} (hq : 0 ≤ q) :
    agmonF q / 4 ≤ agmonF (q / 2) := by
  have hmono : MonotoneOn (fun x : ℝ => agmonF (x / 2) - agmonF x / 4) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · have hc : Continuous agmonF :=
        continuous_iff_continuousAt.mpr fun x => (agmonF_hasDerivAt x).continuousAt
      exact ((hc.comp (continuous_id.div_const 2)).sub (hc.div_const 4)).continuousOn
    · intro x _
      have hd1 : HasDerivAt (fun y : ℝ => agmonF (y / 2)) (Real.arsinh (x / 2) * (1 / 2)) x := by
        have hlin : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := by
          simpa using (hasDerivAt_id x).div_const (2 : ℝ)
        exact (agmonF_hasDerivAt (x / 2)).comp x hlin
      exact (hd1.sub ((agmonF_hasDerivAt x).div_const 4)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hd1 : HasDerivAt (fun y : ℝ => agmonF (y / 2)) (Real.arsinh (x / 2) * (1 / 2)) x := by
        have hlin : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := by
          simpa using (hasDerivAt_id x).div_const (2 : ℝ)
        exact (agmonF_hasDerivAt (x / 2)).comp x hlin
      have hd : HasDerivAt (fun y : ℝ => agmonF (y / 2) - agmonF y / 4)
          (Real.arsinh (x / 2) * (1 / 2) - Real.arsinh x / 4) x :=
        hd1.sub ((agmonF_hasDerivAt x).div_const 4)
      rw [hd.deriv]
      have hars : Real.arsinh x ≤ 2 * Real.arsinh (x / 2) := by
        rw [← Real.sinh_le_sinh, Real.sinh_arsinh, Real.sinh_two_mul,
          Real.sinh_arsinh, Real.cosh_arsinh]
        have hsq : 1 ≤ Real.sqrt (1 + (x / 2) ^ 2) :=
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (1 + (x / 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        nlinarith [hx.le]
      linarith
  have h0 := hmono (le_refl 0) hq hq
  simp only [zero_div, agmonF_zero, sub_self] at h0
  linarith

private theorem shell_energy_le_exp_half_agmonPhi {α g : ℝ} (hα : 0 < α) (hg0 : 0 < g) (hg1 : g ≤ 1)
    (j : ℕ) :
    g ^ 2 * ((j : ℝ) + 1) ^ 2 ≤
      (2 + 12 / α + 576 / α ^ 2) * Real.exp ((1 / 2 : ℝ) * agmonPhi α g j) := by
  set x : ℝ := (1 / 2 : ℝ) * agmonPhi α g j
  have hq_nn : 0 ≤ g ^ 2 * (j : ℝ) := by positivity
  have hx_nn : 0 ≤ x := by
    dsimp [x, agmonPhi]
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hα.le (by positivity)) (agmonF_nonneg hq_nn))
  have hexp1 : 1 ≤ Real.exp x := Real.one_le_exp hx_nn
  have hexp_lin : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hexp_sq : x ^ 2 / 2 ≤ Real.exp x := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp x hx_nn 2
  have hterm : g ^ 2 * (j : ℝ) ^ 2 ≤ (6 / α + 288 / α ^ 2) * Real.exp x := by
    rcases le_or_gt (g ^ 2 * (j : ℝ)) 1 with hle | hgt
    · have hf := agmonF_ge_small hq_nn hle
      have hsq2 : 2 * Real.sqrt 2 ≤ 3 := by
        have h1 : (2 * Real.sqrt 2) ^ 2 ≤ (3 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      have hf3 : (g ^ 2 * (j : ℝ)) ^ 2 / 3 ≤ agmonF (g ^ 2 * (j : ℝ)) :=
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsq2).trans hf
      have hx_ge : (α / 6) * (g ^ 2 * (j : ℝ) ^ 2) ≤ x := by
        dsimp [x, agmonPhi]
        have h1 := mul_le_mul_of_nonneg_left hf3 (by positivity : 0 ≤ (1 / 2 : ℝ) * (α * (g ^ 2)⁻¹))
        have hrew : (1 / 2 : ℝ) * (α * (g ^ 2)⁻¹) * ((g ^ 2 * (j : ℝ)) ^ 2 / 3) =
            (α / 6) * (g ^ 2 * (j : ℝ) ^ 2) := by
          field_simp [hg0.ne']; ring
        linarith
      have hmul : g ^ 2 * (j : ℝ) ^ 2 ≤ (6 / α) * x := by
        have h1 := mul_le_mul_of_nonneg_left hx_ge (by positivity : 0 ≤ 6 / α)
        have hrew : (6 / α) * ((α / 6) * (g ^ 2 * (j : ℝ) ^ 2)) = g ^ 2 * (j : ℝ) ^ 2 := by
          field_simp [hα.ne']
        linarith
      have h2 : (6 / α) * x ≤ (6 / α) * Real.exp x :=
        mul_le_mul_of_nonneg_left hexp_lin (by positivity)
      have h3 : (6 / α) * Real.exp x ≤ (6 / α + 288 / α ^ 2) * Real.exp x :=
        mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ 288 / α ^ 2 by positivity]) (Real.exp_pos x).le
      exact hmul.trans (h2.trans h3)
    · have hf := agmonF_ge_large hgt.le
      have hlog : (2 : ℝ) / 3 ≤ Real.log (1 + g ^ 2 * (j : ℝ)) := by
        have h1 : Real.log 2 ≤ Real.log (1 + g ^ 2 * (j : ℝ)) :=
          Real.log_le_log (by norm_num) (by linarith)
        linarith [two_thirds_lt_log_two]
      have hf6 : (g ^ 2 * (j : ℝ)) / 6 ≤ agmonF (g ^ 2 * (j : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hlog hq_nn
        linarith
      have hx_ge : (α / 12) * (j : ℝ) ≤ x := by
        dsimp [x, agmonPhi]
        have h1 := mul_le_mul_of_nonneg_left hf6 (by positivity : 0 ≤ (1 / 2 : ℝ) * (α * (g ^ 2)⁻¹))
        have hrew : (1 / 2 : ℝ) * (α * (g ^ 2)⁻¹) * ((g ^ 2 * (j : ℝ)) / 6) = (α / 12) * (j : ℝ) := by
          field_simp [hg0.ne']; ring
        linarith
      have hx2 : ((α / 12) * (j : ℝ)) ^ 2 / 2 ≤ x ^ 2 / 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx_ge 2) (by norm_num)
      have hj2 : (j : ℝ) ^ 2 ≤ (288 / α ^ 2) * (x ^ 2 / 2) := by
        have h1 := mul_le_mul_of_nonneg_left hx2 (by positivity : 0 ≤ 288 / α ^ 2)
        have hrew : (288 / α ^ 2) * (((α / 12) * (j : ℝ)) ^ 2 / 2) = (j : ℝ) ^ 2 := by
          field_simp [hα.ne']; ring
        linarith
      have hg2 : g ^ 2 ≤ 1 := by nlinarith
      have hgj2 : g ^ 2 * (j : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := by nlinarith [sq_nonneg (j : ℝ)]
      have h2 : (288 / α ^ 2) * (x ^ 2 / 2) ≤ (288 / α ^ 2) * Real.exp x :=
        mul_le_mul_of_nonneg_left hexp_sq (by positivity)
      have h3 : (288 / α ^ 2) * Real.exp x ≤ (6 / α + 288 / α ^ 2) * Real.exp x :=
        mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ 6 / α by positivity]) (Real.exp_pos x).le
      exact hgj2.trans (hj2.trans (h2.trans h3))
  have hsq : g ^ 2 * ((j : ℝ) + 1) ^ 2 ≤ 2 * (g ^ 2 * (j : ℝ) ^ 2) + 2 := by
    have hg2 : g ^ 2 ≤ 1 := by nlinarith
    have h1 : ((j : ℝ) + 1) ^ 2 ≤ 2 * (j : ℝ) ^ 2 + 2 := by nlinarith [sq_nonneg ((j : ℝ) - 1)]
    nlinarith [sq_nonneg g]
  have h2 : 2 * (g ^ 2 * (j : ℝ) ^ 2) + 2 ≤ 2 * ((6 / α + 288 / α ^ 2) * Real.exp x) + 2 * Real.exp x := by
    linarith
  have hrew : 2 * ((6 / α + 288 / α ^ 2) * Real.exp x) + 2 * Real.exp x =
      (2 + 12 / α + 576 / α ^ 2) * Real.exp x := by ring
  linarith

theorem ShellSystem.single_link_moment_and_excess_tail (sys : ShellSystem H M P)
    (Win : Submodule ℂ H) [FiniteDimensional ℂ Win]
    (E : ℝ) (hE : 0 ≤ E)
    (hWin_inv : ∀ ψ ∈ Win, sys.A ψ ∈ Win)
    (hWin_norm : ∀ ψ ∈ Win, ‖sys.A ψ‖ ≤ E * ‖ψ‖)
    (e : Fin M) (R : ℝ) (hR : 0 ≤ R) (φ : H) (hφ : φ ∈ Win) :
    let α := sys.agmonAlpha
    let C1 := sys.C0 + 1
    let K_α := 2 + 12 / α + 576 / α ^ 2
    let Excess := sys.shells.filter fun j => R < sys.g * ((j e : ℝ) + 1)
    let P_exc : H →L[ℂ] H := ∑ j ∈ Excess, sys.Q j
    (‖sys.T e φ‖ ≤ Real.sqrt 2 * K_α * Real.exp (2 * α * (E + C1)) * ‖φ‖) ∧
    (‖(sys.T e - (R ^ 2 : ℂ) • (1 : H →L[ℂ] H)) (P_exc φ)‖ ≤
      Real.sqrt 2 * K_α *
        Real.exp (2 * α * (E + C1) -
          (α / 2) * (sys.g ^ 2)⁻¹ * agmonF (sys.g * max (R - sys.g) 0)) * ‖φ‖) ∧
    (2 ≤ R →
      ‖(sys.T e - (R ^ 2 : ℂ) • (1 : H →L[ℂ] H)) (P_exc φ)‖ ≤
        Real.sqrt 2 * K_α *
          Real.exp (2 * α * (E + C1) - (α / 8) * (sys.g ^ 2)⁻¹ * agmonF (sys.g * R)) * ‖φ‖) := by
  intro α C1 K_α Excess P_exc
  have hα : 0 < α := sys.agmonAlpha_pos
  have hK_pos : 0 < K_α := by dsimp [K_α]; positivity
  have hQ_norm : ∀ j (v : H), ‖sys.Q j v‖ ≤ ‖v‖ := by
    intro j v
    by_cases h0 : sys.Q j v = 0
    · rw [h0, norm_zero]; exact norm_nonneg v
    · have hsq : ‖sys.Q j v‖ ^ 2 ≤ ‖sys.Q j v‖ * ‖v‖ := by
        have h1 : ⟪sys.Q j v, sys.Q j v⟫_ℂ = ⟪sys.Q j v, v⟫_ℂ := by
          rw [isSelfAdjoint_inner (sys.Q_sa j), sys.Q_apply_idem, ← isSelfAdjoint_inner (sys.Q_sa j)]
        have h2 : ‖sys.Q j v‖ ^ 2 = (⟪sys.Q j v, v⟫_ℂ).re := by
          rw [← h1, inner_self_re_eq]
        rw [h2]
        exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      have hpos : 0 < ‖sys.Q j v‖ := norm_pos_iff.mpr h0
      nlinarith
  have hT_shell_norm : ∀ (j : Fin M → ℕ) (v : H),
      ‖sys.T e (sys.Q j v)‖ ≤ sys.g ^ 2 * ((j e : ℝ) + 1) ^ 2 * ‖sys.Q j v‖ := by
    intro j v
    let Mj : ℝ := sys.g ^ 2 * ((j e : ℝ) + 1) ^ 2
    have hMj_nn : 0 ≤ Mj := by dsimp [Mj]; positivity
    let S : H →L[ℂ] H := sys.Q j * sys.T e * sys.Q j
    let B : H →L[ℂ] H := S - ((Mj / 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)
    have hS_sa : IsSelfAdjoint S := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      change ⟪sys.Q j (sys.T e (sys.Q j x)), y⟫_ℂ = ⟪x, sys.Q j (sys.T e (sys.Q j y))⟫_ℂ
      rw [isSelfAdjoint_inner (sys.Q_sa j), isSelfAdjoint_inner (sys.T_sa e),
        ← isSelfAdjoint_inner (sys.Q_sa j)]
    have hB_sa : IsSelfAdjoint B := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      change ⟪S x - ((Mj / 2 : ℝ) : ℂ) • x, y⟫_ℂ = ⟪x, S y - ((Mj / 2 : ℝ) : ℂ) • y⟫_ℂ
      rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        isSelfAdjoint_inner hS_sa]
    have hquad : ∀ u : H, |(⟪u, B u⟫_ℂ).re| ≤ (Mj / 2) * ‖u‖ ^ 2 := by
      intro u
      have hSu : (⟪u, S u⟫_ℂ).re = (⟪sys.Q j u, sys.T e (sys.Q j u)⟫_ℂ).re := by
        change (⟪u, sys.Q j (sys.T e (sys.Q j u))⟫_ℂ).re = _
        rw [← isSelfAdjoint_inner (sys.Q_sa j)]
      have hlo : 0 ≤ (⟪u, S u⟫_ℂ).re := by
        rw [hSu]; exact (by positivity : 0 ≤ sys.g ^ 2 * (j e : ℝ) ^ 2 * ‖sys.Q j u‖ ^ 2).trans
          (sys.T_lower e j u)
      have hhi : (⟪u, S u⟫_ℂ).re ≤ Mj * ‖u‖ ^ 2 := by
        rw [hSu]
        exact (sys.T_upper e j u).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hQ_norm j u) 2) hMj_nn)
      have hBu : (⟪u, B u⟫_ℂ).re = (⟪u, S u⟫_ℂ).re - (Mj / 2) * ‖u‖ ^ 2 := by
        change (⟪u, S u - ((Mj / 2 : ℝ) : ℂ) • u⟫_ℂ).re = _
        rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul, inner_self_re_eq]
      rw [hBu, abs_le]; constructor <;> linarith
    have hBnorm := selfAdjoint_norm_le_of_quad_abs hB_sa (by linarith) hquad (sys.Q j v)
    have hSQ : S (sys.Q j v) = sys.T e (sys.Q j v) := by
      change sys.Q j (sys.T e (sys.Q j (sys.Q j v))) = sys.T e (sys.Q j v)
      rw [sys.Q_apply_idem]
      have hcomm := congrArg (fun op : H →L[ℂ] H => op (sys.Q j v)) (sys.T_diag e j)
      change sys.Q j (sys.T e (sys.Q j v)) = sys.T e (sys.Q j (sys.Q j v)) at hcomm
      rw [hcomm, sys.Q_apply_idem]
    have hsplit : S (sys.Q j v) = B (sys.Q j v) + ((Mj / 2 : ℝ) : ℂ) • sys.Q j v := by
      change S (sys.Q j v) = (S (sys.Q j v) - ((Mj / 2 : ℝ) : ℂ) • sys.Q j v) +
        ((Mj / 2 : ℝ) : ℂ) • sys.Q j v
      abel
    rw [← hSQ, hsplit]
    calc
      ‖B (sys.Q j v) + ((Mj / 2 : ℝ) : ℂ) • sys.Q j v‖
          ≤ ‖B (sys.Q j v)‖ + ‖((Mj / 2 : ℝ) : ℂ) • sys.Q j v‖ := norm_add_le _ _
      _ ≤ (Mj / 2) * ‖sys.Q j v‖ + (Mj / 2) * ‖sys.Q j v‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        linarith
      _ = Mj * ‖sys.Q j v‖ := by ring
  have hTexc_shell_norm : ∀ j ∈ Excess, ∀ v : H,
      ‖(sys.T e - (R ^ 2 : ℂ) • (1 : H →L[ℂ] H)) (sys.Q j v)‖ ≤
        sys.g ^ 2 * ((j e : ℝ) + 1) ^ 2 * ‖sys.Q j v‖ := by
    intro j hj v
    have hRlt : R < sys.g * ((j e : ℝ) + 1) := (Finset.mem_filter.mp hj).2
    let Mj : ℝ := sys.g ^ 2 * ((j e : ℝ) + 1) ^ 2
    have hMj_nn : 0 ≤ Mj := by dsimp [Mj]; positivity
    have hR2_le : R ^ 2 ≤ Mj := by
      have h1 : R ^ 2 ≤ (sys.g * ((j e : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ hR hRlt.le 2
      dsimp [Mj]; linarith [show (sys.g * ((j e : ℝ) + 1)) ^ 2 = sys.g ^ 2 * ((j e : ℝ) + 1) ^ 2 by ring]
    let B : H →L[ℂ] H := sys.Q j * (sys.T e - (R ^ 2 : ℂ) • (1 : H →L[ℂ] H)) * sys.Q j
    have hB_sa : IsSelfAdjoint B := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      change ⟪sys.Q j (sys.T e (sys.Q j x) - (R ^ 2 : ℂ) • sys.Q j x), y⟫_ℂ =
        ⟪x, sys.Q j (sys.T e (sys.Q j y) - (R ^ 2 : ℂ) • sys.Q j y)⟫_ℂ
      rw [isSelfAdjoint_inner (sys.Q_sa j), ← isSelfAdjoint_inner (sys.Q_sa j) x,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        ← Complex.ofReal_pow, Complex.conj_ofReal, isSelfAdjoint_inner (sys.T_sa e)]
    have hquad : ∀ u : H, |(⟪u, B u⟫_ℂ).re| ≤ Mj * ‖u‖ ^ 2 := by
      intro u
      have hBu : (⟪u, B u⟫_ℂ).re =
          (⟪sys.Q j u, sys.T e (sys.Q j u)⟫_ℂ).re - R ^ 2 * ‖sys.Q j u‖ ^ 2 := by
        change (⟪u, sys.Q j (sys.T e (sys.Q j u) - (R ^ 2 : ℂ) • sys.Q j u)⟫_ℂ).re = _
        rw [← isSelfAdjoint_inner (sys.Q_sa j), inner_sub_right, inner_smul_right, Complex.sub_re,
          ← Complex.ofReal_pow, Complex.re_ofReal_mul, inner_self_re_eq]
      have hlo : 0 ≤ (⟪sys.Q j u, sys.T e (sys.Q j u)⟫_ℂ).re :=
        (by positivity : 0 ≤ sys.g ^ 2 * (j e : ℝ) ^ 2 * ‖sys.Q j u‖ ^ 2).trans (sys.T_lower e j u)
      have hhi : (⟪sys.Q j u, sys.T e (sys.Q j u)⟫_ℂ).re ≤ Mj * ‖sys.Q j u‖ ^ 2 := sys.T_upper e j u
      have hQle : ‖sys.Q j u‖ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hQ_norm j u) 2
      have hR2q : R ^ 2 * ‖sys.Q j u‖ ^ 2 ≤ Mj * ‖u‖ ^ 2 :=
        mul_le_mul hR2_le hQle (sq_nonneg _) hMj_nn
      have hMjq : Mj * ‖sys.Q j u‖ ^ 2 ≤ Mj * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_left hQle hMj_nn
      rw [hBu, abs_le]; constructor <;> nlinarith [sq_nonneg R, sq_nonneg ‖sys.Q j u‖]
    have hBQ : B (sys.Q j v) = (sys.T e - (R ^ 2 : ℂ) • (1 : H →L[ℂ] H)) (sys.Q j v) := by
      change sys.Q j (sys.T e (sys.Q j (sys.Q j v)) - (R ^ 2 : ℂ) • sys.Q j (sys.Q j v)) =
        sys.T e (sys.Q j v) - (R ^ 2 : ℂ) • sys.Q j v
      rw [sys.Q_apply_idem, map_sub, map_smul, sys.Q_apply_idem]
      have hcomm := congrArg (fun op : H →L[ℂ] H => op (sys.Q j v)) (sys.T_diag e j)
      change sys.Q j (sys.T e (sys.Q j v)) = sys.T e (sys.Q j (sys.Q j v)) at hcomm
      rw [hcomm, sys.Q_apply_idem]
    rw [← hBQ]
    exact selfAdjoint_norm_le_of_quad_abs hB_sa hMj_nn hquad (sys.Q j v)
  let bCap : ℝ := (∑ j ∈ sys.shells, agmonPhi α sys.g (j e)) + 1
  have hbCap_ge : ∀ j ∈ sys.shells, agmonPhi α sys.g (j e) ≤ bCap := by
    intro j hj
    have hle : agmonPhi α sys.g (j e) ≤ ∑ k ∈ sys.shells, agmonPhi α sys.g (k e) :=
      Finset.single_le_sum (f := fun k => agmonPhi α sys.g (k e))
        (fun k _ => by
          dsimp [agmonPhi]
          exact mul_nonneg (mul_nonneg hα.le (inv_nonneg.mpr (sq_nonneg _)))
            (agmonF_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))) hj
    dsimp [bCap]; linarith
  have hW_bound := sys.agmon_uniform_bound Win E hE hWin_inv hWin_norm {e} bCap φ hφ
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hW_bound
  have hW_sq : ∑ j ∈ sys.shells, Real.exp (2 * agmonPhi α sys.g (j e)) * ‖sys.Q j φ‖ ^ 2 ≤
      2 * Real.exp (4 * α * (E + C1)) * ‖φ‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hW_bound 2
    rw [sys.diagWeight_norm_sq] at h1
    have hlhs : ∑ j ∈ sys.shells, (sys.agmonWeight {e} α bCap j) ^ 2 * ‖sys.Q j φ‖ ^ 2 =
        ∑ j ∈ sys.shells, Real.exp (2 * agmonPhi α sys.g (j e)) * ‖sys.Q j φ‖ ^ 2 := by
      apply Finset.sum_congr rfl; intro j hj
      dsimp [ShellSystem.agmonWeight]
      rw [Finset.sum_singleton, min_eq_right (hbCap_ge j hj), ← Real.exp_natCast_mul]
      push_cast; rfl
    rw [hlhs] at h1
    have hrhs : (Real.sqrt 2 * Real.exp (2 * α * (E + C1)) * ‖φ‖) ^ 2 =
        2 * Real.exp (4 * α * (E + C1)) * ‖φ‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_natCast_mul]
      have hexp : ((2 : ℕ) : ℝ) * (2 * α * (E + C1)) = 4 * α * (E + C1) := by push_cast; ring
      rw [hexp]
    linarith
  have hTe_orth : ∀ j ∈ sys.shells, ∀ j' ∈ sys.shells, j ≠ j' →
      ⟪sys.T e (sys.Q j φ), sys.T e (sys.Q j' φ)⟫_ℂ = 0 := by
    intro j _ j' _ hne
    have hcomm1 : sys.T e (sys.Q j φ) = sys.Q j (sys.T e φ) := by
      have h := congrArg (fun op : H →L[ℂ] H => op φ) (sys.T_diag e j); exact h.symm
    have hcomm2 : sys.T e (sys.Q j' φ) = sys.Q j' (sys.T e φ) := by
      have h := congrArg (fun op : H →L[ℂ] H => op φ) (sys.T_diag e j'); exact h.symm
    rw [hcomm1, hcomm2]
    exact sys.inner_Q_orth hne _ _
  have hTe_norm_sq : ‖sys.T e φ‖ ^ 2 = ∑ j ∈ sys.shells, ‖sys.T e (sys.Q j φ)‖ ^ 2 := by
    have hsum_v : sys.T e φ = ∑ j ∈ sys.shells, sys.T e (sys.Q j φ) := by
      conv_lhs => rw [← sys.Q_sum φ]
      exact map_sum (sys.T e) _ _
    have h1 : ((‖sys.T e φ‖ ^ 2 : ℝ) : ℂ) = ⟪sys.T e φ, sys.T e φ⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    have h2 : ⟪sys.T e φ, sys.T e φ⟫_ℂ = ∑ j ∈ sys.shells, ((‖sys.T e (sys.Q j φ)‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [hsum_v]
      rw [sum_inner]
      apply Finset.sum_congr rfl; intro j hj
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      · intro j' hj' hne; exact hTe_orth j hj j' hj' (Ne.symm hne)
      · intro hnot; exact absurd hj hnot
    have h3 := congrArg Complex.re (h1.trans h2)
    rw [Complex.ofReal_re, Complex.re_sum] at h3
    simp only [Complex.ofReal_re] at h3
    exact h3
  have hExc_norm_sq :
      ‖(sys.T e - (R ^ 2 : ℂ) • (1 : H →L[ℂ] H)) (P_exc φ)‖ ^ 2 =
        ∑ j ∈ Excess, ‖(sys.T e - (R ^ 2 : ℂ) • (1 : H →L[ℂ] H)) (sys.Q j φ)‖ ^ 2 := by
    let Op : H →L[ℂ] H := sys.T e - (R ^ 2 : ℂ) • (1 : H →L[ℂ] H)
    have hOp_comm : ∀ j, Op (sys.Q j φ) = sys.Q j (Op φ) := by
      intro j
      change sys.T e (sys.Q j φ) - (R ^ 2 : ℂ) • sys.Q j φ =
        sys.Q j (sys.T e φ - (R ^ 2 : ℂ) • φ)
      rw [map_sub, map_smul]
      have h := congrArg (fun op : H →L[ℂ] H => op φ) (sys.T_diag e j)
      change sys.Q j (sys.T e φ) = sys.T e (sys.Q j φ) at h
      rw [h]
    have hsum_v : Op (P_exc φ) = ∑ j ∈ Excess, Op (sys.Q j φ) := by
      dsimp [P_exc]; rw [clm_sum_apply, map_sum]
    have h1 : ((‖Op (P_exc φ)‖ ^ 2 : ℝ) : ℂ) = ⟪Op (P_exc φ), Op (P_exc φ)⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    have h2 : ⟪Op (P_exc φ), Op (P_exc φ)⟫_ℂ = ∑ j ∈ Excess, ((‖Op (sys.Q j φ)‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [hsum_v]
      rw [sum_inner]
      apply Finset.sum_congr rfl; intro j hj
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      · intro j' _ hne; rw [hOp_comm j, hOp_comm j']; exact sys.inner_Q_orth (Ne.symm hne) _ _
      · intro hnot; exact absurd hj hnot
    have h3 := congrArg Complex.re (h1.trans h2)
    rw [Complex.ofReal_re, Complex.re_sum] at h3
    simp only [Complex.ofReal_re] at h3
    exact h3
  have hpart1 : ‖sys.T e φ‖ ≤ Real.sqrt 2 * K_α * Real.exp (2 * α * (E + C1)) * ‖φ‖ := by
    have hsq : ‖sys.T e φ‖ ^ 2 ≤ (Real.sqrt 2 * K_α * Real.exp (2 * α * (E + C1)) * ‖φ‖) ^ 2 := by
      rw [hTe_norm_sq]
      have hterm : ∀ j ∈ sys.shells,
          ‖sys.T e (sys.Q j φ)‖ ^ 2 ≤ K_α ^ 2 * (Real.exp (2 * agmonPhi α sys.g (j e)) * ‖sys.Q j φ‖ ^ 2) := by
        intro j _
        have h1 := hT_shell_norm j φ
        have h2 : sys.g ^ 2 * ((j e : ℝ) + 1) ^ 2 ≤
            K_α * Real.exp ((1 / 2 : ℝ) * agmonPhi α sys.g (j e)) :=
          shell_energy_le_exp_half_agmonPhi hα sys.hg0 sys.hg1 (j e)
        have hphi_nn : 0 ≤ agmonPhi α sys.g (j e) :=
          mul_nonneg (mul_nonneg hα.le (inv_nonneg.mpr (sq_nonneg _)))
            (agmonF_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
        have h3 : (sys.g ^ 2 * ((j e : ℝ) + 1) ^ 2) ^ 2 ≤
            K_α ^ 2 * Real.exp (2 * agmonPhi α sys.g (j e)) := by
          have hp := pow_le_pow_left₀ (by positivity) h2 2
          conv at hp => rhs; rw [mul_pow, ← Real.exp_natCast_mul]
          have hexp : Real.exp (((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * agmonPhi α sys.g (j e))) ≤
              Real.exp (2 * agmonPhi α sys.g (j e)) :=
            Real.exp_le_exp.mpr (by push_cast; linarith)
          exact hp.trans (mul_le_mul_of_nonneg_left hexp (sq_nonneg K_α))
        have h1sq := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [mul_pow] at h1sq
        exact h1sq.trans ((mul_le_mul_of_nonneg_right h3 (sq_nonneg _)).trans_eq (by ring))
      have hsum : ∑ j ∈ sys.shells, ‖sys.T e (sys.Q j φ)‖ ^ 2 ≤
          K_α ^ 2 * (2 * Real.exp (4 * α * (E + C1)) * ‖φ‖ ^ 2) := by
        calc
          ∑ j ∈ sys.shells, ‖sys.T e (sys.Q j φ)‖ ^ 2
              ≤ ∑ j ∈ sys.shells, K_α ^ 2 * (Real.exp (2 * agmonPhi α sys.g (j e)) * ‖sys.Q j φ‖ ^ 2) :=
            Finset.sum_le_sum hterm
          _ = K_α ^ 2 * ∑ j ∈ sys.shells, Real.exp (2 * agmonPhi α sys.g (j e)) * ‖sys.Q j φ‖ ^ 2 := by
            rw [← Finset.mul_sum]
          _ ≤ K_α ^ 2 * (2 * Real.exp (4 * α * (E + C1)) * ‖φ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hW_sq (sq_nonneg K_α)
      have hrhs : (Real.sqrt 2 * K_α * Real.exp (2 * α * (E + C1)) * ‖φ‖) ^ 2 =
          K_α ^ 2 * (2 * Real.exp (4 * α * (E + C1)) * ‖φ‖ ^ 2) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.exp_natCast_mul]
        have hexp : ((2 : ℕ) : ℝ) * (2 * α * (E + C1)) = 4 * α * (E + C1) := by push_cast; ring
        rw [hexp]; ring
      linarith
    have hrhs_nn : 0 ≤ Real.sqrt 2 * K_α * Real.exp (2 * α * (E + C1)) * ‖φ‖ := by positivity
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hsq
  have hpart2 :
      ‖(sys.T e - (R ^ 2 : ℂ) • (1 : H →L[ℂ] H)) (P_exc φ)‖ ≤
        Real.sqrt 2 * K_α *
          Real.exp (2 * α * (E + C1) -
            (α / 2) * (sys.g ^ 2)⁻¹ * agmonF (sys.g * max (R - sys.g) 0)) * ‖φ‖ := by
    let tailExp : ℝ := α * (sys.g ^ 2)⁻¹ * agmonF (sys.g * max (R - sys.g) 0)
    have hsq : ‖(sys.T e - (R ^ 2 : ℂ) • (1 : H →L[ℂ] H)) (P_exc φ)‖ ^ 2 ≤
        (Real.sqrt 2 * K_α * Real.exp (2 * α * (E + C1) - tailExp / 2) * ‖φ‖) ^ 2 := by
      rw [hExc_norm_sq]
      have hterm : ∀ j ∈ Excess,
          ‖(sys.T e - (R ^ 2 : ℂ) • (1 : H →L[ℂ] H)) (sys.Q j φ)‖ ^ 2 ≤
            (K_α ^ 2 * Real.exp (-tailExp)) *
              (Real.exp (2 * agmonPhi α sys.g (j e)) * ‖sys.Q j φ‖ ^ 2) := by
        intro j hj
        have hRlt : R < sys.g * ((j e : ℝ) + 1) := (Finset.mem_filter.mp hj).2
        have hmax_le : max (R - sys.g) 0 ≤ sys.g * (j e : ℝ) := by
          apply max_le
          · linarith
          · exact mul_nonneg sys.hg0.le (Nat.cast_nonneg _)
        have harg_le : sys.g * max (R - sys.g) 0 ≤ sys.g ^ 2 * (j e : ℝ) := by
          have := mul_le_mul_of_nonneg_left hmax_le sys.hg0.le
          linarith [show sys.g * (sys.g * (j e : ℝ)) = sys.g ^ 2 * (j e : ℝ) by ring]
        have hF_le : agmonF (sys.g * max (R - sys.g) 0) ≤ agmonF (sys.g ^ 2 * (j e : ℝ)) :=
          agmonF_mono (Set.mem_Ici.mpr (mul_nonneg sys.hg0.le (le_max_right _ _)))
            (Set.mem_Ici.mpr (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))) harg_le
        have htail_le : tailExp ≤ agmonPhi α sys.g (j e) := by
          dsimp [tailExp, agmonPhi]
          exact mul_le_mul_of_nonneg_left hF_le (by positivity)
        have h1 := hTexc_shell_norm j hj φ
        have h2 : sys.g ^ 2 * ((j e : ℝ) + 1) ^ 2 ≤
            K_α * Real.exp ((1 / 2 : ℝ) * agmonPhi α sys.g (j e)) :=
          shell_energy_le_exp_half_agmonPhi hα sys.hg0 sys.hg1 (j e)
        have h3 : (sys.g ^ 2 * ((j e : ℝ) + 1) ^ 2) ^ 2 ≤
            (K_α ^ 2 * Real.exp (-tailExp)) * Real.exp (2 * agmonPhi α sys.g (j e)) := by
          have hp := pow_le_pow_left₀ (by positivity) h2 2
          conv at hp => rhs; rw [mul_pow, ← Real.exp_natCast_mul]
          have hexp : Real.exp (((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * agmonPhi α sys.g (j e))) ≤
              Real.exp (-tailExp) * Real.exp (2 * agmonPhi α sys.g (j e)) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by push_cast; linarith)
          exact hp.trans ((mul_le_mul_of_nonneg_left hexp (sq_nonneg K_α)).trans_eq (by ring))
        have h1sq := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [mul_pow] at h1sq
        exact h1sq.trans ((mul_le_mul_of_nonneg_right h3 (sq_nonneg _)).trans_eq (by ring))
      have hsub_sum :
          ∑ j ∈ Excess, Real.exp (2 * agmonPhi α sys.g (j e)) * ‖sys.Q j φ‖ ^ 2 ≤
            ∑ j ∈ sys.shells, Real.exp (2 * agmonPhi α sys.g (j e)) * ‖sys.Q j φ‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      have hsum : ∑ j ∈ Excess, ‖(sys.T e - (R ^ 2 : ℂ) • (1 : H →L[ℂ] H)) (sys.Q j φ)‖ ^ 2 ≤
          (K_α ^ 2 * Real.exp (-tailExp)) * (2 * Real.exp (4 * α * (E + C1)) * ‖φ‖ ^ 2) := by
        calc
          _ ≤ ∑ j ∈ Excess, (K_α ^ 2 * Real.exp (-tailExp)) *
                (Real.exp (2 * agmonPhi α sys.g (j e)) * ‖sys.Q j φ‖ ^ 2) :=
            Finset.sum_le_sum hterm
          _ = (K_α ^ 2 * Real.exp (-tailExp)) *
                ∑ j ∈ Excess, Real.exp (2 * agmonPhi α sys.g (j e)) * ‖sys.Q j φ‖ ^ 2 := by
            rw [← Finset.mul_sum]
          _ ≤ (K_α ^ 2 * Real.exp (-tailExp)) * (2 * Real.exp (4 * α * (E + C1)) * ‖φ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hsub_sum.trans hW_sq) (by positivity)
      have hrhs : (Real.sqrt 2 * K_α * Real.exp (2 * α * (E + C1) - tailExp / 2) * ‖φ‖) ^ 2 =
          (K_α ^ 2 * Real.exp (-tailExp)) * (2 * Real.exp (4 * α * (E + C1)) * ‖φ‖ ^ 2) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.exp_natCast_mul]
        have hexp : Real.exp (((2 : ℕ) : ℝ) * (2 * α * (E + C1) - tailExp / 2)) =
            Real.exp (-tailExp) * Real.exp (4 * α * (E + C1)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      linarith
    have hrhs_nn : 0 ≤ Real.sqrt 2 * K_α * Real.exp (2 * α * (E + C1) - tailExp / 2) * ‖φ‖ := by
      positivity
    have hrew : tailExp / 2 = (α / 2) * (sys.g ^ 2)⁻¹ * agmonF (sys.g * max (R - sys.g) 0) := by
      dsimp [tailExp]; ring
    rw [← hrew, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hsq
  refine ⟨hpart1, hpart2, ?_⟩
  intro hR2
  have hhalf : R / 2 ≤ max (R - sys.g) 0 := by
    have : R / 2 ≤ R - sys.g := by linarith [sys.hg1]
    exact this.trans (le_max_left _ _)
  have harg : sys.g * R / 2 ≤ sys.g * max (R - sys.g) 0 := by
    have := mul_le_mul_of_nonneg_left hhalf sys.hg0.le
    linarith [show sys.g * (R / 2) = sys.g * R / 2 by ring]
  have hF1 : agmonF (sys.g * R / 2) ≤ agmonF (sys.g * max (R - sys.g) 0) :=
    agmonF_mono (Set.mem_Ici.mpr (div_nonneg (mul_nonneg sys.hg0.le hR) (by norm_num)))
      (Set.mem_Ici.mpr (mul_nonneg sys.hg0.le (le_max_right _ _))) harg
  have hF2 : agmonF (sys.g * R) / 4 ≤ agmonF (sys.g * R / 2) :=
    agmonF_half_ge_quarter (mul_nonneg sys.hg0.le hR)
  have hexp_le :
      Real.exp (2 * α * (E + C1) - (α / 2) * (sys.g ^ 2)⁻¹ * agmonF (sys.g * max (R - sys.g) 0)) ≤
      Real.exp (2 * α * (E + C1) - (α / 8) * (sys.g ^ 2)⁻¹ * agmonF (sys.g * R)) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left (hF2.trans hF1) (by positivity : 0 ≤ (α / 2) * (sys.g ^ 2)⁻¹)
    linarith [show (α / 2) * (sys.g ^ 2)⁻¹ * (agmonF (sys.g * R) / 4) =
      (α / 8) * (sys.g ^ 2)⁻¹ * agmonF (sys.g * R) by ring]
  exact hpart2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (norm_nonneg _))

end ShellConcentration

section ClusterCounting

inductive RootedTree (V : Type*) where
  | node : V → List (RootedTree V) → RootedTree V

def RootedTree.root {V : Type*} : RootedTree V → V
  | .node v _ => v

def RootedTree.verts {V : Type*} [DecidableEq V] : RootedTree V → Finset V
  | .node v cs => insert v (cs.foldr (fun c acc => c.verts ∪ acc) ∅)

def RootedTree.size {V : Type*} : RootedTree V → ℕ
  | .node _ cs => 1 + (cs.map RootedTree.size).sum

def RootedTree.valid {V : Type*} {D : ℕ} (nbr : V → Fin D → Option V) : RootedTree V → Prop
  | .node v cs =>
    (∀ c ∈ cs, ∃ d : Fin D, nbr v d = some c.root) ∧ (∀ c ∈ cs, c.valid nbr)

theorem RootedTree.valid_node {V : Type*} {D : ℕ} (nbr : V → Fin D → Option V)
    (v : V) (cs : List (RootedTree V)) :
    (RootedTree.node v cs).valid nbr ↔
      (∀ c ∈ cs, ∃ d : Fin D, nbr v d = some c.root) ∧ (∀ c ∈ cs, c.valid nbr) := by
  rw [RootedTree.valid]

def RootedTree.addChild {V : Type*} [DecidableEq V] (u w : V) : RootedTree V → RootedTree V
  | .node v cs =>
    if v = u then .node v (.node w [] :: cs)
    else .node v (go cs)
where
  go : List (RootedTree V) → List (RootedTree V)
    | [] => []
    | c :: rest =>
      if u ∈ c.verts then c.addChild u w :: rest
      else c :: go rest

theorem RootedTree.root_mem_verts {V : Type*} [DecidableEq V] (t : RootedTree V) :
    t.root ∈ t.verts := by
  cases t with
  | node v cs => simp [RootedTree.root, RootedTree.verts]

private theorem mem_foldr_verts {V : Type*} [DecidableEq V] (cs : List (RootedTree V)) (x : V) :
    x ∈ cs.foldr (fun c acc => c.verts ∪ acc) ∅ ↔ ∃ c ∈ cs, x ∈ c.verts := by
  induction cs with
  | nil => simp
  | cons c rest ih => simp [ih]

theorem RootedTree.addChild_root {V : Type*} [DecidableEq V] (u w : V) (t : RootedTree V) :
    (t.addChild u w).root = t.root := by
  cases t with
  | node v cs =>
    unfold RootedTree.addChild
    split_ifs <;> rfl

theorem RootedTree.size_pos {V : Type*} (t : RootedTree V) : 1 ≤ t.size := by
  cases t; simp [RootedTree.size]

private theorem RootedTree.size_lt_of_mem {V : Type*} {v : V} {cs : List (RootedTree V)}
    {c : RootedTree V} (hc : c ∈ cs) : c.size < (RootedTree.node v cs).size := by
  have hle : c.size ≤ (cs.map RootedTree.size).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hc)
  simp only [RootedTree.size]
  omega

theorem RootedTree.addChild_props {V : Type*} [DecidableEq V] {D : ℕ}
    (nbr : V → Fin D → Option V) (u w : V) (hEdge : ∃ d : Fin D, nbr u d = some w) :
    ∀ (t : RootedTree V), u ∈ t.verts → t.valid nbr →
      (t.addChild u w).verts = insert w t.verts ∧
      (t.addChild u w).size = t.size + 1 ∧
      (t.addChild u w).valid nbr := by
  intro t
  induction hsz : t.size using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    cases t with
    | node v cs =>
      have ihc : ∀ c ∈ cs, u ∈ c.verts → c.valid nbr →
          (c.addChild u w).verts = insert w c.verts ∧
          (c.addChild u w).size = c.size + 1 ∧
          (c.addChild u w).valid nbr := fun c hc =>
        ih c.size (hsz ▸ RootedTree.size_lt_of_mem hc) c rfl
      intro hu hval
      have hval' := (RootedTree.valid_node nbr v cs).mp hval
      unfold RootedTree.addChild
      by_cases hvu : v = u
      · subst hvu
        simp only [↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · ext x; simp [RootedTree.verts, or_left_comm]
        · simp [RootedTree.size, ← hsz]; omega
        · rw [RootedTree.valid_node]
          refine ⟨?_, ?_⟩
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · simpa [RootedTree.root] using hEdge
            · exact hval'.1 c hc
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · simp [RootedTree.valid]
            · exact hval'.2 c hc
      · simp only [hvu, ↓reduceIte]
        have hu_cs : ∃ c ∈ cs, u ∈ c.verts := by
          rw [RootedTree.verts, Finset.mem_insert, mem_foldr_verts] at hu
          rcases hu with rfl | h
          · exact absurd rfl hvu
          · exact h
        have hgo : ∀ (l : List (RootedTree V)),
            (∀ c ∈ l, u ∈ c.verts → c.valid nbr →
              (c.addChild u w).verts = insert w c.verts ∧
              (c.addChild u w).size = c.size + 1 ∧
              (c.addChild u w).valid nbr) →
            (∀ c ∈ l, ∃ d : Fin D, nbr v d = some c.root) →
            (∀ c ∈ l, c.valid nbr) →
            (∃ c ∈ l, u ∈ c.verts) →
            ((RootedTree.addChild.go u w l).foldr (fun c acc => c.verts ∪ acc) ∅ =
              insert w (l.foldr (fun c acc => c.verts ∪ acc) ∅)) ∧
            (((RootedTree.addChild.go u w l).map RootedTree.size).sum =
              (l.map RootedTree.size).sum + 1) ∧
            (∀ c ∈ RootedTree.addChild.go u w l, ∃ d : Fin D, nbr v d = some c.root) ∧
            (∀ c ∈ RootedTree.addChild.go u w l, c.valid nbr) := by
          intro l
          induction l with
          | nil => intro _ _ _ ⟨c, hc, _⟩; simp at hc
          | cons c rest ihr =>
            intro hih hedge hvl hex
            unfold RootedTree.addChild.go
            by_cases huc : u ∈ c.verts
            · simp only [huc, ↓reduceIte]
              obtain ⟨hv1, hs1, hval1⟩ := hih c (List.mem_cons_self ..) huc (hvl c (List.mem_cons_self ..))
              refine ⟨?_, ?_, ?_, ?_⟩
              · ext x; simp [hv1]
              · simp [hs1]; omega
              · intro c' hc'
                rcases List.mem_cons.mp hc' with rfl | hc'
                · rw [RootedTree.addChild_root]; exact hedge c (List.mem_cons_self ..)
                · exact hedge c' (List.mem_cons_of_mem _ hc')
              · intro c' hc'
                rcases List.mem_cons.mp hc' with rfl | hc'
                · exact hval1
                · exact hvl c' (List.mem_cons_of_mem _ hc')
            · simp only [huc, ↓reduceIte]
              have hex' : ∃ c' ∈ rest, u ∈ c'.verts := by
                rcases hex with ⟨c', hc', huc'⟩
                rcases List.mem_cons.mp hc' with rfl | hc'
                · exact absurd huc' huc
                · exact ⟨c', hc', huc'⟩
              obtain ⟨hv2, hs2, hedge2, hval2⟩ := ihr
                (fun c' hc' => hih c' (List.mem_cons_of_mem _ hc'))
                (fun c' hc' => hedge c' (List.mem_cons_of_mem _ hc'))
                (fun c' hc' => hvl c' (List.mem_cons_of_mem _ hc')) hex'
              refine ⟨?_, ?_, ?_, ?_⟩
              · ext x; simp [hv2]
              · simp [hs2]; omega
              · intro c' hc'
                rcases List.mem_cons.mp hc' with rfl | hc'
                · exact hedge c' (List.mem_cons_self ..)
                · exact hedge2 c' hc'
              · intro c' hc'
                rcases List.mem_cons.mp hc' with rfl | hc'
                · exact hvl c' (List.mem_cons_self ..)
                · exact hval2 c' hc'
        obtain ⟨hv, hs, hedge, hvl⟩ := hgo cs ihc hval'.1 hval'.2 hu_cs
        refine ⟨?_, ?_, (RootedTree.valid_node nbr v _).mpr ⟨hedge, hvl⟩⟩
        · ext x; simp [RootedTree.verts, hv, or_left_comm]
        · simp [RootedTree.size, hs, ← hsz]; omega

theorem exists_spanning_tree {V : Type*} [DecidableEq V] {D : ℕ}
    (nbr : V → Fin D → Option V) (S : Finset V) (root : V) (hroot : root ∈ S)
    (hconn : ∀ T ⊆ S, T.Nonempty → T ≠ S →
      ∃ u ∈ T, ∃ w ∈ S \ T, ∃ d : Fin D, nbr u d = some w) :
    ∃ t : RootedTree V, t.root = root ∧ t.verts = S ∧ t.size = S.card ∧ t.valid nbr := by
  have hgrow : ∀ (m : ℕ) (t : RootedTree V),
      t.root = root → t.verts ⊆ S → t.size = t.verts.card → t.valid nbr →
      (S \ t.verts).card = m →
      ∃ t' : RootedTree V, t'.root = root ∧ t'.verts = S ∧ t'.size = S.card ∧ t'.valid nbr := by
    intro m
    induction m with
    | zero =>
      intro t hrt hsub hsz hval hdiff
      have heq : t.verts = S := by
        have hempty : S \ t.verts = ∅ := Finset.card_eq_zero.mp hdiff
        exact Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hempty)
      exact ⟨t, hrt, heq, by rw [hsz, heq], hval⟩
    | succ m ih =>
      intro t hrt hsub hsz hval hdiff
      have hne : t.verts ≠ S := by
        intro h; rw [h, Finset.sdiff_self] at hdiff; simp at hdiff
      have hnonempty : t.verts.Nonempty := ⟨t.root, t.root_mem_verts⟩
      obtain ⟨u, hu, w, hw, d, hd⟩ := hconn t.verts hsub hnonempty hne
      have hwS : w ∈ S := (Finset.mem_sdiff.mp hw).1
      have hw_not : w ∉ t.verts := (Finset.mem_sdiff.mp hw).2
      obtain ⟨hv', hs', hval'⟩ := RootedTree.addChild_props nbr u w ⟨d, hd⟩ t hu hval
      refine ih (t.addChild u w) (by rw [RootedTree.addChild_root, hrt]) ?_ ?_ hval' ?_
      · rw [hv']; exact Finset.insert_subset_iff.mpr ⟨hwS, hsub⟩
      · rw [hs', hv', Finset.card_insert_of_notMem hw_not, hsz]
      · have hsd : S \ insert w t.verts = (S \ t.verts).erase w := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
        rw [hv', hsd, Finset.card_erase_of_mem hw, hdiff]
        omega
  let t0 : RootedTree V := .node root []
  have ht0_verts : t0.verts = {root} := by simp [t0, RootedTree.verts]
  refine hgrow (S \ t0.verts).card t0 rfl (by rw [ht0_verts]; exact Finset.singleton_subset_iff.mpr hroot)
    (by simp [t0, RootedTree.size, RootedTree.verts]) (by simp [t0, RootedTree.valid]) rfl

def dfsDecodeGo {V : Type*} [DecidableEq V] {D : ℕ} (nbr : V → Fin D → Option V)
    (stack : List V) (vis : Finset V) : List (Option (Fin D)) → Finset V
  | [] => vis
  | none :: rest => dfsDecodeGo nbr stack.tail vis rest
  | some d :: rest =>
    match stack with
    | [] => vis
    | u :: _ =>
      match nbr u d with
      | none => vis
      | some w => dfsDecodeGo nbr (w :: stack) (insert w vis) rest

def dfsDecode {V : Type*} [DecidableEq V] {D : ℕ} (nbr : V → Fin D → Option V)
    (v0 : V) (code : List (Option (Fin D))) : Finset V :=
  dfsDecodeGo nbr [v0] {v0} code

def encodeTree {V : Type*} {D : ℕ} (nbr : V → Fin D → Option V) :
    (t : RootedTree V) → t.valid nbr → List (Option (Fin D))
  | .node v cs, hval =>
    let hval' := (RootedTree.valid_node nbr v cs).mp hval
    encodeChildren v cs hval'.1 hval'.2
where
  encodeChildren (v : V) : (cs : List (RootedTree V)) →
      (∀ c ∈ cs, ∃ d : Fin D, nbr v d = some c.root) →
      (∀ c ∈ cs, c.valid nbr) → List (Option (Fin D))
    | [], _, _ => []
    | c :: rest, hedge, hvl =>
      let d := Classical.choose (hedge c (List.mem_cons_self ..))
      (some d :: encodeTree nbr c (hvl c (List.mem_cons_self ..)) ++ [none]) ++
        encodeChildren v rest (fun c' hc' => hedge c' (List.mem_cons_of_mem _ hc'))
          (fun c' hc' => hvl c' (List.mem_cons_of_mem _ hc'))

theorem encodeTree_spec {V : Type*} [DecidableEq V] {D : ℕ} (nbr : V → Fin D → Option V) :
    ∀ (t : RootedTree V) (hval : t.valid nbr),
      (encodeTree nbr t hval).length = 2 * (t.size - 1) ∧
      ∀ (st : List V) (vis : Finset V) (rest : List (Option (Fin D))),
        t.root ∈ vis →
        dfsDecodeGo nbr (t.root :: st) vis (encodeTree nbr t hval ++ rest) =
          dfsDecodeGo nbr (t.root :: st) (t.verts ∪ vis) rest := by
  intro t
  induction hsz : t.size using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    cases t with
    | node v cs =>
      have ihc : ∀ c ∈ cs, ∀ (hc : c.valid nbr),
          (encodeTree nbr c hc).length = 2 * (c.size - 1) ∧
          ∀ (st : List V) (vis : Finset V) (rest : List (Option (Fin D))),
            c.root ∈ vis →
            dfsDecodeGo nbr (c.root :: st) vis (encodeTree nbr c hc ++ rest) =
              dfsDecodeGo nbr (c.root :: st) (c.verts ∪ vis) rest := fun c hc =>
        ih c.size (hsz ▸ RootedTree.size_lt_of_mem hc) c rfl
      intro hval
      have hval' := (RootedTree.valid_node nbr v cs).mp hval
      have hchildren : ∀ (l : List (RootedTree V))
          (hih : ∀ c ∈ l, ∀ (hc : c.valid nbr),
            (encodeTree nbr c hc).length = 2 * (c.size - 1) ∧
            ∀ (st : List V) (vis : Finset V) (rest : List (Option (Fin D))),
              c.root ∈ vis →
              dfsDecodeGo nbr (c.root :: st) vis (encodeTree nbr c hc ++ rest) =
                dfsDecodeGo nbr (c.root :: st) (c.verts ∪ vis) rest)
          (hedge : ∀ c ∈ l, ∃ d : Fin D, nbr v d = some c.root)
          (hvl : ∀ c ∈ l, c.valid nbr),
          (encodeTree.encodeChildren nbr v l hedge hvl).length = 2 * (l.map RootedTree.size).sum ∧
          ∀ (st : List V) (vis : Finset V) (rest : List (Option (Fin D))),
            dfsDecodeGo nbr (v :: st) vis (encodeTree.encodeChildren nbr v l hedge hvl ++ rest) =
              dfsDecodeGo nbr (v :: st) ((l.foldr (fun c acc => c.verts ∪ acc) ∅) ∪ vis) rest := by
        intro l
        induction l with
        | nil =>
          intro _ _ _
          exact ⟨by simp [encodeTree.encodeChildren], fun st vis rest => by simp [encodeTree.encodeChildren]⟩
        | cons c rest ihr =>
          intro hih hedge hvl
          have hc_val := hvl c (List.mem_cons_self ..)
          obtain ⟨hlen_c, hrun_c⟩ := hih c (List.mem_cons_self ..) hc_val
          obtain ⟨hlen_r, hrun_r⟩ := ihr
            (fun c' hc' => hih c' (List.mem_cons_of_mem _ hc'))
            (fun c' hc' => hedge c' (List.mem_cons_of_mem _ hc'))
            (fun c' hc' => hvl c' (List.mem_cons_of_mem _ hc'))
          have hc_pos : 1 ≤ c.size := c.size_pos
          constructor
          · simp only [encodeTree.encodeChildren, List.length_append, List.length_cons,
              List.length_nil, hlen_c, hlen_r, List.map_cons, List.sum_cons]
            omega
          · intro st vis rest'
            simp only [encodeTree.encodeChildren, List.cons_append, List.append_assoc]
            set d := Classical.choose (hedge c (List.mem_cons_self ..))
            have hd : nbr v d = some c.root := Classical.choose_spec (hedge c (List.mem_cons_self ..))
            simp only [dfsDecodeGo, hd]
            rw [hrun_c (v :: st) (insert c.root vis) _ (Finset.mem_insert_self _ _)]
            simp only [dfsDecodeGo, List.tail_cons, List.nil_append]
            rw [hrun_r st (c.verts ∪ insert c.root vis) rest']
            congr 1
            ext x
            have hrc : c.root ∈ c.verts := c.root_mem_verts
            simp only [Finset.mem_union, Finset.mem_insert, List.foldr_cons]
            constructor
            · rintro (h | h | rfl | h)
              · exact Or.inl (Or.inr h)
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inl hrc)
              · exact Or.inr h
            · rintro ((h | h) | h)
              · exact Or.inr (Or.inl h)
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inr h))
      obtain ⟨hlen, hrun⟩ := hchildren cs ihc hval'.1 hval'.2
      constructor
      · simp only [encodeTree, hlen]
        rw [← hsz]
        simp only [RootedTree.size]
        omega
      · intro st vis rest hvin
        simp only [RootedTree.root] at hvin
        simp only [encodeTree, RootedTree.root]
        rw [hrun st vis rest]
        congr 1
        ext x
        simp only [RootedTree.verts, Finset.mem_union, Finset.mem_insert]
        constructor
        · intro h; tauto
        · rintro ((rfl | h) | h)
          · exact Or.inr hvin
          · exact Or.inl h
          · exact Or.inr h

theorem card_connected_clusters_le {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (nbr : V → Fin D → Option V) (v0 : V) (k : ℕ) :
    let Clusters := (Finset.univ : Finset (Finset V)).filter fun S =>
      S.card = k ∧ v0 ∈ S ∧
      ∀ T ⊆ S, T.Nonempty → T ≠ S → ∃ u ∈ T, ∃ w ∈ S \ T, ∃ d : Fin D, nbr u d = some w
    Clusters.card ≤ (D + 1) ^ (2 * (k - 1)) := by
  intro Clusters
  let enc : Finset V → (Fin (2 * (k - 1)) → Option (Fin D)) := fun S =>
    if h : S ∈ Clusters then
      have hS := (Finset.mem_filter.mp h).2
      let htree := exists_spanning_tree nbr S v0 hS.2.1 hS.2.2
      let t := Classical.choose htree
      let ht := Classical.choose_spec htree
      let code := encodeTree nbr t ht.2.2.2
      fun i => code[i.1]'(by
        have hl := (encodeTree_spec nbr t ht.2.2.2).1
        rw [hl, ht.2.2.1, hS.1]
        exact i.2)
    else fun _ => none
  have hinj : Set.InjOn enc (Clusters : Set (Finset V)) := by
    intro S1 hS1 S2 hS2 heq
    have hdec (S : Finset V) (hS : S ∈ Clusters) :
        dfsDecode nbr v0 (List.ofFn (enc S)) = S := by
      have hSp := (Finset.mem_filter.mp hS).2
      let htree := exists_spanning_tree nbr S v0 hSp.2.1 hSp.2.2
      let t := Classical.choose htree
      let ht := Classical.choose_spec htree
      let code := encodeTree nbr t ht.2.2.2
      have hlen : code.length = 2 * (k - 1) := by
        have hl := (encodeTree_spec nbr t ht.2.2.2).1
        rw [hl, ht.2.2.1, hSp.1]
      have hlist : List.ofFn (enc S) = code := by
        apply List.ext_getElem
        · rw [List.length_ofFn, hlen]
        · intro i h1 h2
          rw [List.getElem_ofFn]
          simp only [enc, hS, ↓reduceDIte]
          rfl
      rw [hlist]
      have hrt : t.root = v0 := ht.1
      have hvs : t.verts = S := ht.2.1
      have hval : t.valid nbr := ht.2.2.2
      have hrun := (encodeTree_spec nbr t hval).2 [] {v0} [] (by rw [hrt]; simp)
      rw [List.append_nil, hrt, hvs] at hrun
      unfold dfsDecode
      dsimp only [code]
      rw [hrun]
      simp only [dfsDecodeGo]
      ext x
      simp only [Finset.mem_union, Finset.mem_singleton]
      exact ⟨fun h => h.elim id (fun hx => hx ▸ hSp.2.1), Or.inl⟩
    rw [← hdec S1 hS1, ← hdec S2 hS2, heq]
  have hcard := Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _) hinj
  simpa [Fintype.card_fun, Fintype.card_option] using hcard

theorem connected_cluster_union_bound {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (nbr : V → Fin D → Option V) (v0 : V) (k : ℕ)
    (prob : Finset V → ℝ) (p0 : ℝ) (hp0 : 0 ≤ p0)
    (hprob : ∀ S : Finset V, S.card = k → v0 ∈ S → prob S ≤ p0) :
    let Clusters := (Finset.univ : Finset (Finset V)).filter fun S =>
      S.card = k ∧ v0 ∈ S ∧
      ∀ T ⊆ S, T.Nonempty → T ≠ S → ∃ u ∈ T, ∃ w ∈ S \ T, ∃ d : Fin D, nbr u d = some w
    ∑ S ∈ Clusters, prob S ≤ ((D + 1) ^ (2 * (k - 1)) : ℝ) * p0 := by
  intro Clusters
  calc
    ∑ S ∈ Clusters, prob S ≤ ∑ _S ∈ Clusters, p0 :=
      Finset.sum_le_sum fun S hS => hprob S (Finset.mem_filter.mp hS).2.1 (Finset.mem_filter.mp hS).2.2.1
    _ = (Clusters.card : ℝ) * p0 := by simp
    _ ≤ ((D + 1) ^ (2 * (k - 1)) : ℝ) * p0 := by
      apply mul_le_mul_of_nonneg_right _ hp0
      exact_mod_cast card_connected_clusters_le nbr v0 k

end ClusterCounting

end Digitization.AgmonWeight
