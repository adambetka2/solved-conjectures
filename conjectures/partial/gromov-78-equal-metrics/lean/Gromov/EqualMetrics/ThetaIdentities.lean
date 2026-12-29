module

public import Gromov.EqualMetrics.ThetaFunctions
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Real
open Complex Filter Topology Set
open Gromov.EqualMetrics.Theta

namespace Gromov.EqualMetrics.ThetaId

lemma differentiable_deriv_c {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Differentiable ℂ (deriv f) :=
  analyticOnNhd_univ_iff_differentiable.mp
    ((analyticOnNhd_univ_iff_differentiable.mpr hf).deriv)

lemma deriv_comp_add_const_c {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c z : ℂ) :
    deriv (fun w => f (w + c)) z = deriv f (z + c) := by
  have h1 : HasDerivAt (fun w => f (w + c)) (deriv f (z + c) * 1) z :=
    (hf (z + c)).hasDerivAt.comp z ((hasDerivAt_id z).add_const c)
  simpa using h1.deriv

lemma deriv_comp_neg_c {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    deriv (fun w => f (-w)) z = -deriv f (-z) := by
  have h1 : HasDerivAt (fun w => f (-w)) (deriv f (-z) * (-1)) z :=
    (hf (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
  simpa using h1.deriv

lemma t1_deriv_add_pi (z : ℂ) : deriv t1 (z + Real.pi) = -deriv t1 z := by
  rw [← deriv_comp_add_const_c differentiable_t1 Real.pi z, show (fun w => t1 (w + Real.pi)) = fun w => -t1 w from funext t1_add_pi]
  exact (differentiable_t1 z).hasDerivAt.neg.deriv

lemma t2_deriv_add_pi (z : ℂ) : deriv t2 (z + Real.pi) = -deriv t2 z := by
  rw [← deriv_comp_add_const_c differentiable_t2 Real.pi z, show (fun w => t2 (w + Real.pi)) = fun w => -t2 w from funext t2_add_pi]
  exact (differentiable_t2 z).hasDerivAt.neg.deriv

lemma t1_deriv_add_pi_tau (z : ℂ) :
    deriv t1 (z + Real.pi * tau0) =
      -q0⁻¹ * exp (-2 * z * I) * (deriv t1 z - 2 * I * t1 z) := by
  rw [← deriv_comp_add_const_c differentiable_t1 (Real.pi * tau0) z,
    show (fun w => t1 (w + Real.pi * tau0)) = fun w => -q0⁻¹ * exp (-2 * w * I) * t1 w from funext t1_add_pi_tau]
  have he : HasDerivAt (fun w : ℂ => exp (-2 * w * I)) ((-2 * I) * exp (-2 * z * I)) z := by
    have ha : HasDerivAt (fun w : ℂ => -2 * w * I) (-2 * I) z := by
      simpa [mul_assoc] using ((hasDerivAt_id z).const_mul (-2 : ℂ)).mul_const I
    exact (Complex.hasDerivAt_exp _ |>.comp z ha).congr_deriv (by ring)
  exact (((he.const_mul (-q0⁻¹)).mul (differentiable_t1 z).hasDerivAt).congr_deriv (by ring)).deriv

lemma t2_deriv_add_pi_tau (z : ℂ) :
    deriv t2 (z + Real.pi * tau0) =
      q0⁻¹ * exp (-2 * z * I) * (deriv t2 z - 2 * I * t2 z) := by
  rw [← deriv_comp_add_const_c differentiable_t2 (Real.pi * tau0) z,
    show (fun w => t2 (w + Real.pi * tau0)) = fun w => q0⁻¹ * exp (-2 * w * I) * t2 w from funext t2_add_pi_tau]
  have he : HasDerivAt (fun w : ℂ => exp (-2 * w * I)) ((-2 * I) * exp (-2 * z * I)) z := by
    have ha : HasDerivAt (fun w : ℂ => -2 * w * I) (-2 * I) z := by
      simpa [mul_assoc] using ((hasDerivAt_id z).const_mul (-2 : ℂ)).mul_const I
    exact (Complex.hasDerivAt_exp _ |>.comp z ha).congr_deriv (by ring)
  exact (((he.const_mul q0⁻¹).mul (differentiable_t2 z).hasDerivAt).congr_deriv (by ring)).deriv

lemma t1_deriv_add_pi_div_two (z : ℂ) : deriv t1 (z + Real.pi / 2) = deriv t2 z := by
  rw [← deriv_comp_add_const_c differentiable_t1 ((Real.pi : ℂ) / 2) z]
  exact congrArg (fun f => deriv f z) (funext t1_add_pi_div_two)

lemma t2_deriv_add_pi_div_two (z : ℂ) : deriv t2 (z + Real.pi / 2) = -deriv t1 z := by
  rw [← deriv_comp_add_const_c differentiable_t2 ((Real.pi : ℂ) / 2) z,
    show (fun w => t2 (w + Real.pi / 2)) = fun w => -t1 w from funext t2_add_pi_div_two]
  exact (differentiable_t1 z).hasDerivAt.neg.deriv

lemma t1_deriv_neg (z : ℂ) : deriv t1 (-z) = deriv t1 z := by
  have h := deriv_comp_neg_c differentiable_t1 z
  rw [show (fun w => t1 (-w)) = -t1 from funext t1_neg, (differentiable_t1 z).hasDerivAt.neg.deriv] at h
  linear_combination h

lemma t2_deriv_neg (z : ℂ) : deriv t2 (-z) = -deriv t2 z := by
  have h := deriv_comp_neg_c differentiable_t2 z
  rw [show (fun w => t2 (-w)) = t2 from funext t2_neg] at h
  linear_combination h

lemma t1_deriv2_neg (z : ℂ) : deriv (deriv t1) (-z) = -deriv (deriv t1) z := by
  have h := deriv_comp_neg_c (differentiable_deriv_c differentiable_t1) z
  rw [show (fun w => deriv t1 (-w)) = deriv t1 from funext t1_deriv_neg] at h
  linear_combination h

lemma t2_deriv2_neg (z : ℂ) : deriv (deriv t2) (-z) = deriv (deriv t2) z := by
  have hd := differentiable_deriv_c differentiable_t2
  have h := deriv_comp_neg_c hd z
  rw [show (fun w => deriv t2 (-w)) = -deriv t2 from funext t2_deriv_neg, (hd z).hasDerivAt.neg.deriv] at h
  linear_combination h

lemma t1_deriv2_add_pi_div_two (z : ℂ) : deriv (deriv t1) (z + Real.pi / 2) = deriv (deriv t2) z := by
  rw [← deriv_comp_add_const_c (differentiable_deriv_c differentiable_t1) ((Real.pi : ℂ) / 2) z]
  exact congrArg (fun f => deriv f z) (funext t1_deriv_add_pi_div_two)

lemma t2_deriv2_add_pi_div_two (z : ℂ) : deriv (deriv t2) (z + Real.pi / 2) = -deriv (deriv t1) z := by
  rw [← deriv_comp_add_const_c (differentiable_deriv_c differentiable_t2) ((Real.pi : ℂ) / 2) z,
    show (fun w => deriv t2 (w + Real.pi / 2)) = fun w => -deriv t1 w from funext t2_deriv_add_pi_div_two]
  exact (differentiable_deriv_c differentiable_t1 z).hasDerivAt.neg.deriv

lemma t1_deriv2_add_pi_tau (z : ℂ) :
    deriv (deriv t1) (z + Real.pi * tau0) =
      -q0⁻¹ * exp (-2 * z * I) * (deriv (deriv t1) z - 4 * I * deriv t1 z - 4 * t1 z) := by
  have hd1 := differentiable_deriv_c differentiable_t1
  rw [← deriv_comp_add_const_c hd1 (Real.pi * tau0) z,
    show (fun w => deriv t1 (w + Real.pi * tau0)) = fun w => -q0⁻¹ * exp (-2 * w * I) * (deriv t1 w - 2 * I * t1 w) from funext t1_deriv_add_pi_tau]
  have he : HasDerivAt (fun w : ℂ => exp (-2 * w * I)) ((-2 * I) * exp (-2 * z * I)) z := by
    have ha : HasDerivAt (fun w : ℂ => -2 * w * I) (-2 * I) z := by
      simpa [mul_assoc] using ((hasDerivAt_id z).const_mul (-2 : ℂ)).mul_const I
    exact (Complex.hasDerivAt_exp _ |>.comp z ha).congr_deriv (by ring)
  have hg : HasDerivAt (fun w => deriv t1 w - 2 * I * t1 w) (deriv (deriv t1) z - 2 * I * deriv t1 z) z :=
    (hd1 z).hasDerivAt.sub ((differentiable_t1 z).hasDerivAt.const_mul (2 * I))
  have h2 : HasDerivAt (fun w => -q0⁻¹ * exp (-2 * w * I) * (deriv t1 w - 2 * I * t1 w))
      (-q0⁻¹ * exp (-2 * z * I) * (deriv (deriv t1) z - 4 * I * deriv t1 z - 4 * t1 z)) z :=
    ((he.const_mul (-q0⁻¹)).mul hg).congr_deriv (by ring_nf; rw [I_sq]; ring)
  exact h2.deriv

lemma conj_deriv_of_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hc : ∀ z, starRingEnd ℂ (f z) = f (starRingEnd ℂ z)) (z : ℂ) :
    starRingEnd ℂ (deriv f z) = deriv f (starRingEnd ℂ z) := by
  have h := (hf z).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at h
  have ht : Tendsto (starRingEnd ℂ) (𝓝[≠] (starRingEnd ℂ z)) (𝓝[≠] z) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_conj.continuousAt (x := starRingEnd ℂ z)).tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun u hu h' =>
        hu (by simpa using congrArg (starRingEnd ℂ) h'))
  have hlim : Tendsto (slope f (starRingEnd ℂ z)) (𝓝[≠] (starRingEnd ℂ z)) (𝓝 (starRingEnd ℂ (deriv f z))) := by
    have hcomp := (continuous_conj.continuousAt.tendsto.comp (h.comp ht))
    refine hcomp.congr fun u => ?_
    simp [slope, smul_eq_mul, map_mul, map_inv₀, map_sub, hc]
  exact tendsto_nhds_unique hlim (hasDerivAt_iff_tendsto_slope.mp (hf (starRingEnd ℂ z)).hasDerivAt)

lemma conj_deriv_t1 (z : ℂ) : starRingEnd ℂ (deriv t1 z) = deriv t1 (starRingEnd ℂ z) :=
  conj_deriv_of_conj differentiable_t1 conj_t1 z

lemma conj_deriv_t2 (z : ℂ) : starRingEnd ℂ (deriv t2 z) = deriv t2 (starRingEnd ℂ z) :=
  conj_deriv_of_conj differentiable_t2 conj_t2 z

lemma conj_deriv2_t2 (z : ℂ) : starRingEnd ℂ (deriv (deriv t2) z) = deriv (deriv t2) (starRingEnd ℂ z) :=
  conj_deriv_of_conj (differentiable_deriv_c differentiable_t2) conj_deriv_t2 z

lemma t3_neg (z : ℂ) : t3 (-z) = t3 z := by
  unfold t3
  rw [← (Equiv.neg ℤ).tsum_eq (fun n : ℤ => t3Term (-z) n)]
  congr 1; funext n
  simp only [t3Term, Equiv.neg_apply, Int.natAbs_neg]
  congr 2; push_cast; ring

lemma t4_neg (z : ℂ) : t4 (-z) = t4 z := by
  unfold t4
  rw [← (Equiv.neg ℤ).tsum_eq (fun n : ℤ => t4Term (-z) n)]
  congr 1; funext n
  simp only [t4Term, Equiv.neg_apply, Int.natAbs_neg, neg_one_zpow_neg]
  congr 2; push_cast; ring

lemma t3_deriv_neg (z : ℂ) : deriv t3 (-z) = -deriv t3 z := by
  have h := deriv_comp_neg_c differentiable_t3 z
  rw [show (fun w => t3 (-w)) = t3 from funext t3_neg] at h
  linear_combination h

lemma t4_deriv_neg (z : ℂ) : deriv t4 (-z) = -deriv t4 z := by
  have h := deriv_comp_neg_c differentiable_t4 z
  rw [show (fun w => t4 (-w)) = t4 from funext t4_neg] at h
  linear_combination h

lemma t2_zero_iff (z : ℂ) :
    t2 z = 0 ↔ ∃ m n : ℤ, z = Real.pi / 2 + (m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0) := by
  rw [← t1_add_pi_div_two, t1_zero_iff]
  constructor
  · rintro ⟨m, n, h⟩; exact ⟨m - 1, n, by push_cast; linear_combination h⟩
  · rintro ⟨m, n, h⟩; exact ⟨m + 1, n, by push_cast; linear_combination h⟩

lemma t4_zero_iff (z : ℂ) :
    t4 z = 0 ↔ ∃ m n : ℤ, z = Real.pi * tau0 / 2 + (m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0) := by
  have hne : exp (↑Real.pi * I / 4) * (Real.exp (Real.pi * imTau / 4) : ℂ) * exp (-z * I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (exp_ne_zero _) ?_) (exp_ne_zero _)
    exact_mod_cast (Real.exp_pos _).ne'
  have hiff : t4 z = 0 ↔ t1 (z + Real.pi * tau0 / 2) = 0 := by
    rw [t1_add_half_pi_tau, mul_eq_zero]; simp [hne]
  rw [hiff, t1_zero_iff]
  constructor
  · rintro ⟨m, n, h⟩; exact ⟨m, n - 1, by push_cast; linear_combination h⟩
  · rintro ⟨m, n, h⟩; exact ⟨m, n + 1, by push_cast; linear_combination h⟩

lemma t3_zero_iff (z : ℂ) :
    t3 z = 0 ↔ ∃ m n : ℤ, z = Real.pi / 2 + Real.pi * tau0 / 2 + (m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0) := by
  rw [← t4_add_pi_div_two, t4_zero_iff]
  constructor
  · rintro ⟨m, n, h⟩; exact ⟨m - 1, n, by push_cast; linear_combination h⟩
  · rintro ⟨m, n, h⟩; exact ⟨m + 1, n, by push_cast; linear_combination h⟩

lemma t1_add_int_pi (m : ℤ) (z : ℂ) : t1 (z + (m : ℂ) * Real.pi) = (-1 : ℂ) ^ m * t1 z := by
  induction m using Int.induction_on with
  | zero => simp
  | succ r ih =>
    rw [show z + (((r : ℤ) + 1 : ℤ) : ℂ) * Real.pi = (z + (((r : ℤ) : ℂ) * Real.pi)) + Real.pi by push_cast; ring,
      t1_add_pi, ih, zpow_add₀ (by norm_num)]; simp
  | pred r ih =>
    have hstep := t1_add_pi (z + ((-(r : ℤ) - 1 : ℤ) : ℂ) * Real.pi)
    rw [show z + ((-(r : ℤ) - 1 : ℤ) : ℂ) * Real.pi + Real.pi = z + ((-(r : ℤ) : ℤ) : ℂ) * Real.pi by push_cast; ring, ih] at hstep
    have hm : (-1 : ℂ) ^ (-(r : ℤ) - 1) = -(-1 : ℂ) ^ (-(r : ℤ)) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num)]; simp
    rw [hm]; exact (neg_eq_iff_eq_neg.mp hstep.symm).trans (by ring)

lemma t2_add_int_pi (m : ℤ) (z : ℂ) : t2 (z + (m : ℂ) * Real.pi) = (-1 : ℂ) ^ m * t2 z := by
  rw [← t1_add_pi_div_two, show z + (m : ℂ) * Real.pi + Real.pi / 2 = (z + Real.pi / 2) + (m : ℂ) * Real.pi by ring,
    t1_add_int_pi, t1_add_pi_div_two]

lemma t3_add_int_pi (m : ℤ) (z : ℂ) : t3 (z + (m : ℂ) * Real.pi) = t3 z := by
  induction m using Int.induction_on with
  | zero => simp
  | succ r ih =>
    rw [show z + (((r : ℤ) + 1 : ℤ) : ℂ) * Real.pi = (z + (((r : ℤ) : ℂ) * Real.pi)) + Real.pi by push_cast; ring,
      t3_add_pi]; exact ih
  | pred r ih =>
    have h := t3_add_pi (z + ((-(r : ℤ) - 1 : ℤ) : ℂ) * Real.pi)
    rw [show z + ((-(r : ℤ) - 1 : ℤ) : ℂ) * Real.pi + Real.pi = z + ((-(r : ℤ) : ℤ) : ℂ) * Real.pi by push_cast; ring] at h
    exact h.symm.trans ih

lemma t4_add_int_pi (m : ℤ) (z : ℂ) : t4 (z + (m : ℂ) * Real.pi) = t4 z := by
  rw [← t3_add_pi_div_two, show z + (m : ℂ) * Real.pi + Real.pi / 2 = (z + Real.pi / 2) + (m : ℂ) * Real.pi by ring,
    t3_add_int_pi, t3_add_pi_div_two]

lemma t2_add_half_pi_tau (z : ℂ) :
    t2 (z + Real.pi * tau0 / 2) =
      -I * exp (↑Real.pi * I / 4) * (Real.exp (Real.pi * imTau / 4) : ℂ) * exp (-z * I) * t3 z := by
  have h := t1_add_half_pi_tau (z + Real.pi / 2)
  rw [show z + Real.pi / 2 + Real.pi * tau0 / 2 = (z + Real.pi * tau0 / 2) + Real.pi / 2 by ring,
    t1_add_pi_div_two, t4_add_pi_div_two] at h
  have he : exp (-(z + Real.pi / 2) * I) = -I * exp (-z * I) := by
    rw [show -(z + Real.pi / 2) * I = -z * I - Real.pi / 2 * I by ring, exp_sub, exp_pi_div_two_mul_I]
    field_simp [I_ne_zero]; rw [I_sq]; ring
  rw [he] at h; linear_combination h

lemma t1_add_pi_tau_sub (z : ℂ) :
    t1 (z - Real.pi * tau0) = -q0⁻¹ * exp (2 * z * I) * t1 z := by
  have h := t1_add_pi_tau (z - Real.pi * tau0)
  rw [sub_add_cancel] at h
  have he : exp (-2 * (z - Real.pi * tau0) * I) = q0 ^ 2 * exp (-2 * z * I) := by
    rw [show -2 * (z - Real.pi * tau0) * I = -2 * z * I + (2 : ℤ) * (↑Real.pi * I * tau0) by push_cast; ring,
      exp_add, exp_intCast_mul, ← q0_eq_exp, zpow_ofNat]; ring
  rw [he] at h
  have hq : q0 ≠ 0 := by simp [q0, r0_pos.ne']
  have he1 : exp (2 * z * I) * exp (-2 * z * I) = 1 := by rw [← exp_add]; simp
  calc t1 (z - Real.pi * tau0)
      = (-q0⁻¹ * exp (2 * z * I)) * (-q0⁻¹ * (q0 ^ 2 * exp (-2 * z * I))) * t1 (z - Real.pi * tau0) := by
          have : (-q0⁻¹ * exp (2 * z * I)) * (-q0⁻¹ * (q0 ^ 2 * exp (-2 * z * I))) = 1 := by
            calc _ = (q0⁻¹ * q0⁻¹ * q0 ^ 2) * (exp (2 * z * I) * exp (-2 * z * I)) := by ring
              _ = 1 := by rw [he1, mul_one]; field_simp [hq]
          rw [this, one_mul]
    _ = -q0⁻¹ * exp (2 * z * I) * t1 z := by rw [h]; ring

lemma t1_deriv_eq_of_zero {m n : ℤ} :
    deriv t1 ((m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0)) ≠ 0 ↔ deriv t1 0 ≠ 0 := by
  have h1 (k : ℤ) (w : ℂ) : deriv t1 (w + (k : ℂ) * Real.pi) = (-1 : ℂ) ^ k * deriv t1 w := by
    rw [← deriv_comp_add_const_c differentiable_t1 ((k : ℂ) * Real.pi) w,
      show (fun u => t1 (u + (k : ℂ) * Real.pi)) = fun u => (-1 : ℂ) ^ k * t1 u from funext (t1_add_int_pi k)]
    exact ((differentiable_t1 w).hasDerivAt.const_mul _).deriv
  have h2 (k : ℤ) (w : ℂ) (hw : t1 w = 0) :
      t1 (w + (k : ℂ) * (Real.pi * tau0)) = 0 ∧
        (deriv t1 (w + (k : ℂ) * (Real.pi * tau0)) ≠ 0 ↔ deriv t1 w ≠ 0) := by
    induction k using Int.induction_on with
    | zero => simp [hw]
    | succ r ih =>
      rw [show w + (((r : ℤ) + 1 : ℤ) : ℂ) * (Real.pi * tau0) =
          (w + (((r : ℤ) : ℂ) * (Real.pi * tau0))) + Real.pi * tau0 by push_cast; ring]
      refine ⟨by rw [t1_add_pi_tau, ih.1, mul_zero], ?_⟩
      rw [t1_deriv_add_pi_tau, ih.1, mul_zero, sub_zero]
      have hne : -q0⁻¹ * exp (-2 * (w + (((r : ℤ) : ℂ) * (Real.pi * tau0))) * I) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (by simp [q0, r0_pos.ne']))) (exp_ne_zero _)
      exact (mul_ne_zero_iff.trans (and_iff_right hne)).trans ih.2
    | pred r ih =>
      have hstep0 := t1_add_pi_tau (w + ((-(r : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0))
      rw [show w + ((-(r : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0) + Real.pi * tau0 =
          w + ((-(r : ℤ) : ℤ) : ℂ) * (Real.pi * tau0) by push_cast; ring, ih.1] at hstep0
      have hne : -q0⁻¹ * exp (-2 * (w + ((-(r : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0)) * I) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (by simp [q0, r0_pos.ne']))) (exp_ne_zero _)
      have hz' : t1 (w + ((-(r : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0)) = 0 :=
        (mul_eq_zero.mp hstep0.symm).resolve_left hne
      have hstep1 := t1_deriv_add_pi_tau (w + ((-(r : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0))
      rw [show w + ((-(r : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0) + Real.pi * tau0 =
          w + ((-(r : ℤ) : ℤ) : ℂ) * (Real.pi * tau0) by push_cast; ring, hz', mul_zero, sub_zero] at hstep1
      refine ⟨hz', ?_⟩
      rw [← ih.2, hstep1]
      exact (mul_ne_zero_iff.trans (and_iff_right hne)).symm
  have hz_m : t1 ((m : ℂ) * Real.pi) = 0 := by
    rw [show (m : ℂ) * Real.pi = 0 + (m : ℂ) * Real.pi by ring, t1_add_int_pi, t1_zero, mul_zero]
  rw [(h2 n ((m : ℂ) * Real.pi) hz_m).2,
    show (m : ℂ) * Real.pi = 0 + (m : ℂ) * Real.pi by ring, h1 m 0]
  simp [zpow_ne_zero]

lemma continuousAt_of_tendsto_nhdsWithin_ne {F : ℂ → ℂ} {z : ℂ}
    (hlim : Tendsto F (𝓝[≠] z) (𝓝 (F z))) : ContinuousAt F z := by
  have : 𝓝 z = pure z ⊔ 𝓝[≠] z := by
    rw [← nhdsWithin_univ, show (univ : Set ℂ) = insert z ({z}ᶜ) by ext w; simp [em],
      nhdsWithin_insert]
  rw [ContinuousAt, this, tendsto_sup]
  exact ⟨tendsto_pure_nhds F z, hlim⟩

lemma differentiable_div_of_simple_zeros {A B : ℂ → ℂ} (hA : Differentiable ℂ A)
    (hB : Differentiable ℂ B)
    (hz : ∀ z, B z = 0 → A z = 0 ∧ deriv B z ≠ 0) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ z, F z * B z = A z := by
  let F : ℂ → ℂ := fun z => if B z = 0 then deriv A z / deriv B z else A z / B z
  refine ⟨F, fun z => ?_, fun z => ?_⟩
  · by_cases hb : B z = 0
    · obtain ⟨ha, hdb⟩ := hz z hb
      have hopen : ∃ U ∈ 𝓝 z, ∀ w ∈ U, w ≠ z → B w ≠ 0 := by
        have hanaB : AnalyticAt ℂ B z := (analyticOnNhd_univ_iff_differentiable.mpr hB) z (mem_univ z)
        rcases hanaB.eventually_eq_zero_or_eventually_ne_zero with heq | hne
        · exfalso
          have h0 : deriv B z = 0 := by simpa [deriv_const'] using Filter.EventuallyEq.deriv_eq heq
          exact hdb h0
        · rw [eventually_nhdsWithin_iff] at hne
          exact ⟨{w | w ≠ z → B w ≠ 0}, hne, fun w hw hne' => hw hne'⟩
      obtain ⟨U, hU, hBne⟩ := hopen
      have hdiff_on : DifferentiableOn ℂ F (U \ {z}) := fun w hw => by
        have hbw : B w ≠ 0 := hBne w hw.1 hw.2
        have heq_ev : F =ᶠ[𝓝 w] fun y => A y / B y := by
          filter_upwards [(isOpen_ne.preimage hB.continuous).mem_nhds hbw] with y hy
          change (if B y = 0 then _ else _) = _; rw [if_neg hy]
        exact (((hA w).div (hB w) hbw).congr_of_eventuallyEq heq_ev).differentiableWithinAt
      have hlim : Tendsto F (𝓝[≠] z) (𝓝 (F z)) := by
        have hslA : Tendsto (slope A z) (𝓝[≠] z) (𝓝 (deriv A z)) :=
          hasDerivAt_iff_tendsto_slope.mp (hA z).hasDerivAt
        have hslB : Tendsto (slope B z) (𝓝[≠] z) (𝓝 (deriv B z)) :=
          hasDerivAt_iff_tendsto_slope.mp (hB z).hasDerivAt
        have hq : Tendsto (fun w => slope A z w / slope B z w) (𝓝[≠] z) (𝓝 (deriv A z / deriv B z)) :=
          hslA.div hslB hdb
        rw [show F z = deriv A z / deriv B z by simp [F, hb]]
        refine hq.congr' ?_
        filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with w hw hne
        have hbw : B w ≠ 0 := hBne w hw hne
        have hsub : w - z ≠ 0 := sub_ne_zero.mpr hne
        change (w - z)⁻¹ * (A w - A z) / ((w - z)⁻¹ * (B w - B z)) = if B w = 0 then _ else A w / B w
        rw [if_neg hbw, ha, hb, sub_zero, sub_zero]
        field_simp [hsub, hbw]
      have hcat : ContinuousAt F z := continuousAt_of_tendsto_nhdsWithin_ne hlim
      exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hU).mp
        ⟨hdiff_on, hcat⟩).differentiableAt hU
    · have heq_ev : F =ᶠ[𝓝 z] fun y => A y / B y := by
        filter_upwards [(isOpen_ne.preimage hB.continuous).mem_nhds hb] with y hy
        change (if B y = 0 then _ else _) = _; rw [if_neg hy]
      exact ((hA z).div (hB z) hb).congr_of_eventuallyEq heq_ev
  · by_cases hb : B z = 0
    · obtain ⟨ha, _⟩ := hz z hb; simp [F, hb, ha]
    · dsimp [F]; rw [if_neg hb, div_mul_cancel₀ _ hb]

lemma differentiable_div_of_double_zeros {A B : ℂ → ℂ} (hA : Differentiable ℂ A)
    (hB : Differentiable ℂ B)
    (hz : ∀ z, B z = 0 → A z = 0 ∧ deriv A z = 0 ∧ deriv B z = 0 ∧ deriv (deriv B) z ≠ 0) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ z, F z * B z = A z := by
  have hfac {G : ℂ → ℂ} (hG : Differentiable ℂ G) {z : ℂ} (hg0 : G z = 0) (hdg0 : deriv G z = 0) :
      Tendsto (fun w => G w / (w - z) ^ 2) (𝓝[≠] z) (𝓝 (deriv (deriv G) z / 2)) := by
    obtain ⟨G1, hG1, hG1_mul⟩ := differentiable_div_of_simple_zeros hG (differentiable_id.sub_const z)
      fun w hw => by
        have hwz : w = z := sub_eq_zero.mp hw
        subst hwz; exact ⟨hg0, by simp⟩
    have hG_eq : G = fun w => G1 w * (w - z) := funext fun w => (hG1_mul w).symm
    have hG'_eq : deriv G = fun w => deriv G1 w * (w - z) + G1 w := funext fun w => by
      have hd := (hG1 w).hasDerivAt.mul ((hasDerivAt_id w).sub_const z)
      have heq_f : G = G1 * fun x => x - z := hG_eq
      rw [heq_f]; simpa using hd.deriv
    have hG1_z : G1 z = 0 := by
      have := congrFun hG'_eq z; simp [hdg0] at this; exact this.symm
    have hdG1_diff := differentiable_deriv_c hG1
    have hG''_z : deriv (deriv G) z = 2 * deriv G1 z := by
      have hd1 : HasDerivAt (fun x => deriv G1 x * (x - z) + G1 x)
          (deriv (deriv G1) z * (z - z) + deriv G1 z * 1 + deriv G1 z) z :=
        ((hdG1_diff z).hasDerivAt.mul ((hasDerivAt_id z).sub_const z)).add (hG1 z).hasDerivAt
      rw [hG'_eq, hd1.deriv]; ring
    have hlim := hasDerivAt_iff_tendsto_slope.mp (hG1 z).hasDerivAt
    rw [show deriv (deriv G) z / 2 = deriv G1 z by rw [hG''_z]; ring]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hne
    have hsub : w - z ≠ 0 := sub_ne_zero.mpr hne
    simp only [slope, smul_eq_mul, vsub_eq_sub, hG1_z, sub_zero, hG_eq]
    field_simp [hsub]
  let F : ℂ → ℂ := fun z => if B z = 0 then deriv (deriv A) z / deriv (deriv B) z else A z / B z
  refine ⟨F, fun z => ?_, fun z => ?_⟩
  · by_cases hb : B z = 0
    · obtain ⟨ha, hda, hdb, hd2b⟩ := hz z hb
      have hopen : ∃ U ∈ 𝓝 z, ∀ w ∈ U, w ≠ z → B w ≠ 0 := by
        have hanaB : AnalyticAt ℂ B z := (analyticOnNhd_univ_iff_differentiable.mpr hB) z (mem_univ z)
        rcases hanaB.eventually_eq_zero_or_eventually_ne_zero with heq | hne
        · exfalso
          have h1_eq : deriv B =ᶠ[𝓝 z] fun _ => (0 : ℂ) :=
            (Filter.EventuallyEq.deriv heq).trans (by simp)
          have h2_eq := Filter.EventuallyEq.deriv_eq h1_eq
          simp [deriv_const'] at h2_eq; exact hd2b h2_eq
        · rw [eventually_nhdsWithin_iff] at hne
          exact ⟨{w | w ≠ z → B w ≠ 0}, hne, fun w hw hne' => hw hne'⟩
      obtain ⟨U, hU, hBne⟩ := hopen
      have hdiff_on : DifferentiableOn ℂ F (U \ {z}) := fun w hw => by
        have hbw : B w ≠ 0 := hBne w hw.1 hw.2
        have heq_ev : F =ᶠ[𝓝 w] fun y => A y / B y := by
          filter_upwards [(isOpen_ne.preimage hB.continuous).mem_nhds hbw] with y hy
          change (if B y = 0 then _ else _) = _; rw [if_neg hy]
        exact (((hA w).div (hB w) hbw).congr_of_eventuallyEq heq_ev).differentiableWithinAt
      have hlim : Tendsto F (𝓝[≠] z) (𝓝 (F z)) := by
        have hlA := hfac hA ha hda
        have hlB := hfac hB hb hdb
        have hq := hlA.div hlB (div_ne_zero hd2b two_ne_zero)
        rw [show deriv (deriv A) z / 2 / (deriv (deriv B) z / 2) = deriv (deriv A) z / deriv (deriv B) z by
          field_simp [hd2b]] at hq
        rw [show F z = deriv (deriv A) z / deriv (deriv B) z by simp [F, hb]]
        refine hq.congr' ?_
        filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with w hw hne
        have hbw : B w ≠ 0 := hBne w hw hne
        have hsub : w - z ≠ 0 := sub_ne_zero.mpr hne
        change (A w / (w - z) ^ 2) / (B w / (w - z) ^ 2) = if B w = 0 then _ else A w / B w
        rw [if_neg hbw]; field_simp [hsub, hbw]
      have hcat : ContinuousAt F z := continuousAt_of_tendsto_nhdsWithin_ne hlim
      exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hU).mp
        ⟨hdiff_on, hcat⟩).differentiableAt hU
    · have heq_ev : F =ᶠ[𝓝 z] fun y => A y / B y := by
        filter_upwards [(isOpen_ne.preimage hB.continuous).mem_nhds hb] with y hy
        change (if B y = 0 then _ else _) = _; rw [if_neg hy]
      exact ((hA z).div (hB z) hb).congr_of_eventuallyEq heq_ev
  · by_cases hb : B z = 0
    · obtain ⟨ha, _⟩ := hz z hb; simp [F, hb, ha]
    · dsimp [F]; rw [if_neg hb, div_mul_cancel₀ _ hb]

lemma eq_of_simple_zeros_div {A B : ℂ → ℂ} {c : ℂ}
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B)
    (hz : ∀ z, B z = 0 → A z = 0 ∧ deriv B z ≠ 0)
    (h1 : ∀ z, B z ≠ 0 → A (z + Real.pi) / B (z + Real.pi) = A z / B z)
    (h2 : ∀ z, B z ≠ 0 → A (z + Real.pi * tau0) / B (z + Real.pi * tau0) = A z / B z)
    {z₀ : ℂ} (hB0 : B z₀ ≠ 0) (hc : A z₀ / B z₀ = c) :
    ∀ z, A z = c * B z := by
  obtain ⟨F, hF, hmul⟩ := differentiable_div_of_simple_zeros hA hB hz
  have hF_eq : ∀ z, B z ≠ 0 → F z = A z / B z := fun z hb => eq_div_of_mul_eq hb (hmul z)
  have hB_ev (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, B w ≠ 0 := by
    have hanaB : AnalyticAt ℂ B z := (analyticOnNhd_univ_iff_differentiable.mpr hB) z (mem_univ z)
    rcases hanaB.eventually_eq_zero_or_eventually_ne_zero with heq | hne
    · exfalso
      have h0 : deriv B z = 0 := by simpa [deriv_const'] using Filter.EventuallyEq.deriv_eq heq
      exact (hz z (mem_of_mem_nhds heq)).2 h0
    · exact hne
  have hper_shift (p : ℂ) (hp : ∀ z, B z ≠ 0 → A (z + p) / B (z + p) = A z / B z) (z : ℂ) :
      F (z + p) = F z := by
    have hne' : ∀ᶠ w in 𝓝[≠] z, B (w + p) ≠ 0 := by
      have ht : Tendsto (fun w : ℂ => w + p) (𝓝[≠] z) (𝓝[≠] (z + p)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun w hw h' => hw (add_right_cancel h'))
      exact ht.eventually (hB_ev (z + p))
    have heq_f : ∀ᶠ w in 𝓝[≠] z, F (w + p) = F w := by
      filter_upwards [hB_ev z, hne'] with w hw hw'
      rw [hF_eq _ hw', hF_eq _ hw, hp w hw]
    exact tendsto_nhds_unique
      (((hF.continuous.comp (continuous_id.add continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq_f)
      (hF.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  intro z
  have := doubly_periodic_const hF (hper_shift Real.pi h1) (hper_shift (Real.pi * tau0) h2) z z₀
  rw [hF_eq z₀ hB0, hc] at this
  rw [← hmul z, this]

lemma eq_of_double_zeros_div {A B : ℂ → ℂ} {c : ℂ}
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B)
    (hz : ∀ z, B z = 0 → A z = 0 ∧ deriv A z = 0 ∧ deriv B z = 0 ∧ deriv (deriv B) z ≠ 0)
    (h1 : ∀ z, B z ≠ 0 → A (z + Real.pi) / B (z + Real.pi) = A z / B z)
    (h2 : ∀ z, B z ≠ 0 → A (z + Real.pi * tau0) / B (z + Real.pi * tau0) = A z / B z)
    {z₀ : ℂ} (hB0 : B z₀ ≠ 0) (hc : A z₀ / B z₀ = c) :
    ∀ z, A z = c * B z := by
  obtain ⟨F, hF, hmul⟩ := differentiable_div_of_double_zeros hA hB hz
  have hF_eq : ∀ z, B z ≠ 0 → F z = A z / B z := fun z hb => eq_div_of_mul_eq hb (hmul z)
  have hB_ev (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, B w ≠ 0 := by
    have hanaB : AnalyticAt ℂ B z := (analyticOnNhd_univ_iff_differentiable.mpr hB) z (mem_univ z)
    rcases hanaB.eventually_eq_zero_or_eventually_ne_zero with heq | hne
    · exfalso
      have h1_eq : deriv B =ᶠ[𝓝 z] fun _ => (0 : ℂ) :=
        (Filter.EventuallyEq.deriv heq).trans (by simp)
      have h2_eq := Filter.EventuallyEq.deriv_eq h1_eq
      simp [deriv_const'] at h2_eq; exact (hz z (mem_of_mem_nhds heq)).2.2.2 h2_eq
    · exact hne
  have hper_shift (p : ℂ) (hp : ∀ z, B z ≠ 0 → A (z + p) / B (z + p) = A z / B z) (z : ℂ) :
      F (z + p) = F z := by
    have hne' : ∀ᶠ w in 𝓝[≠] z, B (w + p) ≠ 0 := by
      have ht : Tendsto (fun w : ℂ => w + p) (𝓝[≠] z) (𝓝[≠] (z + p)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun w hw h' => hw (add_right_cancel h'))
      exact ht.eventually (hB_ev (z + p))
    have heq_f : ∀ᶠ w in 𝓝[≠] z, F (w + p) = F w := by
      filter_upwards [hB_ev z, hne'] with w hw hw'
      rw [hF_eq _ hw', hF_eq _ hw, hp w hw]
    exact tendsto_nhds_unique
      (((hF.continuous.comp (continuous_id.add continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq_f)
      (hF.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  intro z
  have := doubly_periodic_const hF (hper_shift Real.pi h1) (hper_shift (Real.pi * tau0) h2) z z₀
  rw [hF_eq z₀ hB0, hc] at this
  rw [← hmul z, this]

end Gromov.EqualMetrics.ThetaId
end
