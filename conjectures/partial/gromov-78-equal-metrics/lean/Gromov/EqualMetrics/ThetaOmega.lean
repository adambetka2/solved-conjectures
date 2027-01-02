module

public import Gromov.EqualMetrics.ThetaIdentities

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Real
open Complex Filter Topology Set
open Gromov.EqualMetrics.Theta Gromov.EqualMetrics.ThetaId

namespace Gromov.EqualMetrics.ThetaOmega

lemma r0_gt_365 : (365 / 1000 : ℝ) < r0 := by
  have hpi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have h1 : -1.005312 < -Real.pi * imTau := by dsimp [imTau]; linarith
  have h2 : Real.exp (-1.005312) < r0 := Real.exp_lt_exp.mpr h1
  have hsplit : Real.exp 1.005312 = Real.exp 1 * Real.exp 0.005312 := by
    rw [← Real.exp_add]; norm_num
  have he1 : Real.exp 1 < 2.71829 := by linarith [Real.exp_one_lt_d9]
  have he2 : Real.exp 0.005312 < 1.0054 := by
    have hb := Real.exp_bound (x := (0.005312 : ℝ)) (n := 2) (by norm_num) (by norm_num)
    have := (abs_le.mp hb).2
    simp [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have h3 : Real.exp 1.005312 < (1000 / 365 : ℝ) := by
    rw [hsplit]; nlinarith [Real.exp_pos 1, Real.exp_pos 0.005312]
  have h4 : (365 / 1000 : ℝ) < Real.exp (-1.005312) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith
  exact h4.trans h2

lemma r0_lt_367 : r0 < (367 / 1000 : ℝ) := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have h1 : -Real.pi * imTau < -1.00528 := by dsimp [imTau]; linarith
  have h2 : r0 < Real.exp (-1.00528) := Real.exp_lt_exp.mpr h1
  have hsplit : Real.exp 1.00528 = Real.exp 1 * Real.exp 0.00528 := by
    rw [← Real.exp_add]; norm_num
  have he1 : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (1.00528 : ℝ) < Real.exp 0.00528 := by
    linarith [Real.add_one_lt_exp (by norm_num : (0.00528 : ℝ) ≠ 0)]
  have h3 : (1000 / 367 : ℝ) < Real.exp 1.00528 := by
    rw [hsplit]; nlinarith [Real.exp_pos 1, Real.exp_pos 0.00528]
  have h4 : Real.exp (-1.00528) < (367 / 1000 : ℝ) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  exact h2.trans h4

lemma cos_ge_one_sub_sq_div_two (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hnn : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 2 ≤ Real.cos y := fun y hy => by
    have hm : MonotoneOn (fun t => Real.cos t - (1 - t ^ 2 / 2)) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht => by
        rw [interior_Ici] at ht
        have h : HasDerivAt (fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2)) (t - Real.sin t) t :=
          ((Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by ring)
        change 0 ≤ deriv (fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2)) t
        rw [h.deriv]; linarith [Real.sin_le ht.le]
    have h0 := hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) hy hy; simp at h0; linarith
  rcases le_or_gt 0 x with hx | hx
  · exact hnn x hx
  · have := hnn (-x) (by linarith); rw [Real.cos_neg] at this; linarith

lemma sin_ge_sub_cube_div_six {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have hm : MonotoneOn (fun t => Real.sin t - (t - t ^ 3 / 6)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t _ => by
      have h : HasDerivAt (fun u : ℝ => Real.sin u - (u - u ^ 3 / 6)) (Real.cos t - (1 - t ^ 2 / 2)) t :=
        ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring)
      change 0 ≤ deriv (fun u : ℝ => Real.sin u - (u - u ^ 3 / 6)) t
      rw [h.deriv]; linarith [cos_ge_one_sub_sq_div_two t]
  have h0 := hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx hx; simp at h0; linarith

lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hm : MonotoneOn (fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht => by
      rw [interior_Ici] at ht
      have h : HasDerivAt (fun u : ℝ => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u) (Real.sin t - (t - t ^ 3 / 6)) t :=
        ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)
      change 0 ≤ deriv (fun u : ℝ => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u) t
      rw [h.deriv]; linarith [sin_ge_sub_cube_div_six ht.le]
  have h0 := hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx hx; simp at h0; linarith

lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hm : MonotoneOn (fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht => by
      rw [interior_Ici] at ht
      have h : HasDerivAt (fun u : ℝ => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u) ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t :=
        ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)).congr_deriv (by ring)
      change 0 ≤ deriv (fun u : ℝ => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u) t
      rw [h.deriv]; linarith [cos_le_taylor4 ht.le]
  have h0 := hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx hx; simp at h0; linarith

def t1R (x : ℝ) : ℝ :=
  2 * Real.exp (-Real.pi * imTau / 4) *
    ∑' n : ℕ, (-1 : ℝ) ^ (n + tri n) * r0 ^ (2 * tri n) * Real.sin ((2 * n + 1 : ℝ) * x)

def t2R (x : ℝ) : ℝ :=
  2 * Real.exp (-Real.pi * imTau / 4) *
    ∑' n : ℕ, (-1 : ℝ) ^ (tri n) * r0 ^ (2 * tri n) * Real.cos ((2 * n + 1 : ℝ) * x)

def t1Rd (x : ℝ) : ℝ :=
  2 * Real.exp (-Real.pi * imTau / 4) *
    ∑' n : ℕ, (-1 : ℝ) ^ (n + tri n) * r0 ^ (2 * tri n) * (2 * n + 1 : ℝ) * Real.cos ((2 * n + 1 : ℝ) * x)

def t2Rd (x : ℝ) : ℝ :=
  2 * Real.exp (-Real.pi * imTau / 4) *
    ∑' n : ℕ, (-1 : ℝ) ^ (tri n + 1) * r0 ^ (2 * tri n) * (2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * x)

def t2Rdd (x : ℝ) : ℝ :=
  2 * Real.exp (-Real.pi * imTau / 4) *
    ∑' n : ℕ, (-1 : ℝ) ^ (tri n + 1) * r0 ^ (2 * tri n) * (2 * n + 1 : ℝ) ^ 2 * Real.cos ((2 * n + 1 : ℝ) * x)

lemma t1_ofReal (x : ℝ) : t1 x = (t1R x : ℂ) := t1_real_series x
lemma t2_ofReal (x : ℝ) : t2 x = (t2R x : ℂ) := t2_real_series x

lemma two_mul_tri_nat (n : ℕ) : 2 * tri n = n * (n + 1) := by
  have h := two_mul_tri n
  exact_mod_cast h

lemma summable_tail_poly (p : ℕ) :
    Summable (fun n : ℕ => (2 * n + 1 : ℝ) ^ p * r0 ^ (2 * tri n)) := by
  have hs := summable_rpow_poly r0_pos.le r0_lt_one 2 p
  have hs_nat : Summable (fun n : ℕ => (n : ℝ) ^ p * (r0 ^ (n ^ 2) * Real.exp (2 * n))) :=
    (hs.comp_injective Int.ofNat_injective).congr fun n => by
      simp
  have h1 : ∀ n : ℕ, (2 * n + 1 : ℝ) ^ p * r0 ^ (2 * tri n) ≤
      (3 : ℝ) ^ p * ((n : ℝ) ^ p * (r0 ^ (n ^ 2) * Real.exp (2 * n))) + (if n = 0 then (1 : ℝ) else 0) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [tri]
    · simp only [hn, ↓reduceIte, add_zero]
      have h21 : (2 * n + 1 : ℝ) ≤ 3 * n := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
        linarith
      have hpow : (2 * n + 1 : ℝ) ^ p ≤ (3 : ℝ) ^ p * (n : ℝ) ^ p := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h21 p
      have hr := r0_tri_le_sq_lin 0 n
      simp only [mul_zero, zero_mul, add_zero, zero_add, Real.exp_zero, mul_one, one_mul, Int.natAbs_natCast] at hr
      calc (2 * n + 1 : ℝ) ^ p * r0 ^ (2 * tri n)
          ≤ ((3 : ℝ) ^ p * (n : ℝ) ^ p) * (r0 ^ (n ^ 2) * Real.exp (2 * n)) :=
            mul_le_mul hpow hr (pow_nonneg r0_pos.le _) (by positivity)
        _ = (3 : ℝ) ^ p * ((n : ℝ) ^ p * (r0 ^ (n ^ 2) * Real.exp (2 * n))) := by ring
  have hfin : Summable (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun b hb => by simp [Finset.mem_singleton.not.mp hb]
  exact ((hs_nat.mul_left ((3 : ℝ) ^ p)).add hfin).of_nonneg_of_le
    (fun n => mul_nonneg (by positivity) (pow_nonneg r0_pos.le _)) h1

lemma hasDerivAt_real_trig_series {f g : ℕ → ℝ → ℝ} (p : ℕ)
    (hderiv : ∀ n x, HasDerivAt (f n) (g n x) x)
    (hbd : ∀ n x, ‖g n x‖ ≤ (2 * n + 1 : ℝ) ^ p * r0 ^ (2 * tri n))
    (hf0 : Summable (fun n => f n 0)) (x : ℝ) :
    HasDerivAt (fun t => ∑' n : ℕ, f n t) (∑' n : ℕ, g n x) x :=
  hasDerivAt_tsum_of_isPreconnected (summable_tail_poly p) isOpen_univ isPreconnected_univ
    (fun n y _ => hderiv n y) (fun n y _ => hbd n y) (mem_univ 0) hf0 (mem_univ x)

lemma hasDerivAt_t1R (x : ℝ) : HasDerivAt t1R (t1Rd x) x := by
  have h := hasDerivAt_real_trig_series
    (f := fun n t => (-1 : ℝ) ^ (n + tri n) * r0 ^ (2 * tri n) * Real.sin ((2 * n + 1 : ℝ) * t))
    (g := fun n t => (-1 : ℝ) ^ (n + tri n) * r0 ^ (2 * tri n) * (2 * n + 1 : ℝ) * Real.cos ((2 * n + 1 : ℝ) * t))
    1
    (fun n t => by
      have ha : HasDerivAt (fun u : ℝ => (2 * n + 1 : ℝ) * u) (2 * n + 1 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * n + 1 : ℝ)
      exact ((Real.hasDerivAt_sin _ |>.comp t ha).const_mul _).congr_deriv (by ring))
    (fun n t => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg r0_pos.le _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n + 1)]
      calc r0 ^ (2 * tri n) * (2 * n + 1 : ℝ) * |Real.cos ((2 * n + 1 : ℝ) * t)|
          ≤ r0 ^ (2 * tri n) * (2 * n + 1 : ℝ) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (mul_nonneg (pow_nonneg r0_pos.le _) (by positivity))
        _ = (2 * n + 1 : ℝ) ^ 1 * r0 ^ (2 * tri n) := by ring)
    (by simp [summable_zero]) x
  exact h.const_mul (2 * Real.exp (-Real.pi * imTau / 4))

lemma hasDerivAt_t2R (x : ℝ) : HasDerivAt t2R (t2Rd x) x := by
  have h := hasDerivAt_real_trig_series
    (f := fun n t => (-1 : ℝ) ^ (tri n) * r0 ^ (2 * tri n) * Real.cos ((2 * n + 1 : ℝ) * t))
    (g := fun n t => (-1 : ℝ) ^ (tri n + 1) * r0 ^ (2 * tri n) * (2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * t))
    1
    (fun n t => by
      have ha : HasDerivAt (fun u : ℝ => (2 * n + 1 : ℝ) * u) (2 * n + 1 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * n + 1 : ℝ)
      exact ((Real.hasDerivAt_cos _ |>.comp t ha).const_mul _).congr_deriv (by rw [pow_succ]; ring))
    (fun n t => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg r0_pos.le _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n + 1)]
      calc r0 ^ (2 * tri n) * (2 * n + 1 : ℝ) * |Real.sin ((2 * n + 1 : ℝ) * t)|
          ≤ r0 ^ (2 * tri n) * (2 * n + 1 : ℝ) * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (mul_nonneg (pow_nonneg r0_pos.le _) (by positivity))
        _ = (2 * n + 1 : ℝ) ^ 1 * r0 ^ (2 * tri n) := by ring)
    ((summable_tail_poly 0).of_norm_bounded fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg r0_pos.le _), mul_zero, Real.cos_zero, abs_one, mul_one]; simp) x
  exact h.const_mul (2 * Real.exp (-Real.pi * imTau / 4))

lemma hasDerivAt_t2Rd (x : ℝ) : HasDerivAt t2Rd (t2Rdd x) x := by
  have h := hasDerivAt_real_trig_series
    (f := fun n t => (-1 : ℝ) ^ (tri n + 1) * r0 ^ (2 * tri n) * (2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * t))
    (g := fun n t => (-1 : ℝ) ^ (tri n + 1) * r0 ^ (2 * tri n) * (2 * n + 1 : ℝ) ^ 2 * Real.cos ((2 * n + 1 : ℝ) * t))
    2
    (fun n t => by
      have ha : HasDerivAt (fun u : ℝ => (2 * n + 1 : ℝ) * u) (2 * n + 1 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * n + 1 : ℝ)
      exact ((Real.hasDerivAt_sin _ |>.comp t ha).const_mul _).congr_deriv (by ring))
    (fun n t => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg r0_pos.le _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * n + 1 : ℝ) ^ 2)]
      calc r0 ^ (2 * tri n) * (2 * n + 1 : ℝ) ^ 2 * |Real.cos ((2 * n + 1 : ℝ) * t)|
          ≤ r0 ^ (2 * tri n) * (2 * n + 1 : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (mul_nonneg (pow_nonneg r0_pos.le _) (by positivity))
        _ = (2 * n + 1 : ℝ) ^ 2 * r0 ^ (2 * tri n) := by ring)
    (by simp [summable_zero]) x
  exact h.const_mul (2 * Real.exp (-Real.pi * imTau / 4))

lemma deriv_t1_ofReal (x : ℝ) : deriv t1 x = (t1Rd x : ℂ) := by
  have h1 : HasDerivAt (fun u : ℝ => t1 u) (deriv t1 x) x := by
    simpa using (differentiable_t1 x).hasDerivAt.comp_ofReal
  have h2 : HasDerivAt (fun u : ℝ => (t1R u : ℂ)) (t1Rd x : ℂ) x :=
    (hasDerivAt_t1R x).ofReal_comp
  rw [show (fun u : ℝ => t1 u) = fun u : ℝ => (t1R u : ℂ) from funext t1_ofReal] at h1
  exact h1.unique h2

lemma deriv_t2_ofReal (x : ℝ) : deriv t2 x = (t2Rd x : ℂ) := by
  have h1 : HasDerivAt (fun u : ℝ => t2 u) (deriv t2 x) x := by
    simpa using (differentiable_t2 x).hasDerivAt.comp_ofReal
  have h2 : HasDerivAt (fun u : ℝ => (t2R u : ℂ)) (t2Rd x : ℂ) x :=
    (hasDerivAt_t2R x).ofReal_comp
  rw [show (fun u : ℝ => t2 u) = fun u : ℝ => (t2R u : ℂ) from funext t2_ofReal] at h1
  exact h1.unique h2

lemma deriv2_t2_ofReal (x : ℝ) : deriv (deriv t2) x = (t2Rdd x : ℂ) := by
  have h1 : HasDerivAt (fun u : ℝ => deriv t2 u) (deriv (deriv t2) x) x := by
    simpa using (differentiable_deriv_c differentiable_t2 x).hasDerivAt.comp_ofReal
  have h2 : HasDerivAt (fun u : ℝ => (t2Rd u : ℂ)) (t2Rdd x : ℂ) x :=
    (hasDerivAt_t2Rd x).ofReal_comp
  rw [show (fun u : ℝ => deriv t2 u) = fun u : ℝ => (t2Rd u : ℂ) from funext deriv_t2_ofReal] at h1
  exact h1.unique h2

lemma tail_bound_d0 : ∑' k : ℕ, (2 * ((k + 2 : ℕ) : ℝ) + 1) ^ 0 * r0 ^ (2 * tri (k + 2 : ℕ)) ≤ 0.003 := by
  simp only [pow_zero, one_mul]
  have hterm (k : ℕ) : r0 ^ (2 * tri (k + 2 : ℕ)) ≤ (0.367 : ℝ) ^ 6 * (0.1 : ℝ) ^ k := by
    have htri : 2 * tri (k + 2 : ℕ) = (k + 2) * (k + 3) := two_mul_tri_nat (k + 2)
    rw [htri]
    have h1 : r0 ^ ((k + 2) * (k + 3)) ≤ (0.367 : ℝ) ^ ((k + 2) * (k + 3)) :=
      pow_le_pow_left₀ r0_pos.le (by linarith [r0_lt_367]) _
    have h2 : (0.367 : ℝ) ^ ((k + 2) * (k + 3)) ≤ (0.367 : ℝ) ^ 6 * (0.367 : ℝ) ^ (5 * k) := by
      rw [← pow_add]; exact pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 0.367) (by norm_num : (0.367 : ℝ) ≤ 1) (by nlinarith)
    have h3 : (0.367 : ℝ) ^ (5 * k) ≤ (0.1 : ℝ) ^ k := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by norm_num)))
  have hs := (summable_nat_add_iff 2).mpr (by simpa using summable_tail_poly 0)
  have hsum_bd := hs.tsum_le_tsum hterm
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (0.1 : ℝ) < 1)).mul_left _)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hsum_bd
  linarith [hsum_bd]

lemma tail_bound_d1 : ∑' k : ℕ, (2 * ((k + 2 : ℕ) : ℝ) + 1) ^ 1 * r0 ^ (2 * tri (k + 2 : ℕ)) ≤ 0.015 := by
  simp only [pow_one]
  have hlin (k : ℕ) : (2 * ((k + 2 : ℕ) : ℝ) + 1) * (0.367 : ℝ) ^ (5 * k) ≤ 5 * (0.1 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ m ih =>
      have hp : (0.367 : ℝ) ^ (5 * (m + 1)) = (0.367 : ℝ) ^ (5 * m) * (0.367 : ℝ) ^ 5 := by
        rw [show 5 * (m + 1) = 5 * m + 5 by ring, pow_add]
      have hst : (2 * (m + 3 : ℝ) + 1) * (0.367 : ℝ) ^ 5 ≤ (2 * (m + 2 : ℝ) + 1) * 0.1 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      calc (2 * ((m + 1 + 2 : ℕ) : ℝ) + 1) * (0.367 : ℝ) ^ (5 * (m + 1))
          = ((2 * (m + 3 : ℝ) + 1) * (0.367 : ℝ) ^ 5) * (0.367 : ℝ) ^ (5 * m) := by push_cast; rw [hp]; ring
        _ ≤ ((2 * (m + 2 : ℝ) + 1) * 0.1) * (0.367 : ℝ) ^ (5 * m) := mul_le_mul_of_nonneg_right hst (by positivity)
        _ = 0.1 * ((2 * ((m + 2 : ℕ) : ℝ) + 1) * (0.367 : ℝ) ^ (5 * m)) := by simp only [Nat.cast_add, Nat.cast_ofNat]; ring
        _ ≤ 0.1 * (5 * (0.1 : ℝ) ^ m) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 5 * (0.1 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  have hterm (k : ℕ) : (2 * (k + 2 : ℕ) + 1 : ℝ) * r0 ^ (2 * tri (k + 2 : ℕ)) ≤
      5 * (0.367 : ℝ) ^ 6 * (0.1 : ℝ) ^ k := by
    have htri : 2 * tri (k + 2 : ℕ) = (k + 2) * (k + 3) := two_mul_tri_nat (k + 2)
    rw [htri]
    have h1 : r0 ^ ((k + 2) * (k + 3)) ≤ (0.367 : ℝ) ^ 6 * (0.367 : ℝ) ^ (5 * k) := by
      have ha : r0 ^ ((k + 2) * (k + 3)) ≤ (0.367 : ℝ) ^ ((k + 2) * (k + 3)) :=
        pow_le_pow_left₀ r0_pos.le (by linarith [r0_lt_367]) _
      have hb : (0.367 : ℝ) ^ ((k + 2) * (k + 3)) ≤ (0.367 : ℝ) ^ (6 + 5 * k) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
      rw [pow_add] at hb
      exact ha.trans hb
    calc (2 * (k + 2 : ℕ) + 1 : ℝ) * r0 ^ ((k + 2) * (k + 3))
        ≤ (2 * (k + 2 : ℕ) + 1 : ℝ) * ((0.367 : ℝ) ^ 6 * (0.367 : ℝ) ^ (5 * k)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (0.367 : ℝ) ^ 6 * ((2 * (k + 2 : ℕ) + 1 : ℝ) * (0.367 : ℝ) ^ (5 * k)) := by ring
      _ ≤ (0.367 : ℝ) ^ 6 * (5 * (0.1 : ℝ) ^ k) := mul_le_mul_of_nonneg_left (hlin k) (by norm_num)
      _ = 5 * (0.367 : ℝ) ^ 6 * (0.1 : ℝ) ^ k := by ring
  have hs := (summable_nat_add_iff 2).mpr (by simpa using summable_tail_poly 1)
  have hsum_bd := hs.tsum_le_tsum hterm
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (0.1 : ℝ) < 1)).mul_left _)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hsum_bd
  norm_num at hsum_bd
  exact (show (∑' k : ℕ, (2 * ((k + 2 : ℕ) : ℝ) + 1) * r0 ^ (2 * tri (k + 2 : ℕ))) =
    ∑' i : ℕ, (2 * ((i : ℝ) + 2) + 1) * r0 ^ (2 * tri ((i : ℤ) + 2)) by
      congr 1; funext k; simp only [Nat.cast_add, Nat.cast_ofNat]).trans_le (by linarith [hsum_bd])

lemma tail_bound_d2 : ∑' k : ℕ, (2 * ((k + 2 : ℕ) : ℝ) + 1) ^ 2 * r0 ^ (2 * tri (k + 2 : ℕ)) ≤ 0.075 := by
  have hlin (k : ℕ) : (2 * ((k + 2 : ℕ) : ℝ) + 1) ^ 2 * (0.367 : ℝ) ^ (5 * k) ≤ 25 * (0.1 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ m ih =>
      have hp : (0.367 : ℝ) ^ (5 * (m + 1)) = (0.367 : ℝ) ^ (5 * m) * (0.367 : ℝ) ^ 5 := by
        rw [show 5 * (m + 1) = 5 * m + 5 by ring, pow_add]
      have hst : (2 * (m + 3 : ℝ) + 1) ^ 2 * (0.367 : ℝ) ^ 5 ≤ (2 * (m + 2 : ℝ) + 1) ^ 2 * 0.1 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      calc (2 * ((m + 1 + 2 : ℕ) : ℝ) + 1) ^ 2 * (0.367 : ℝ) ^ (5 * (m + 1))
          = ((2 * (m + 3 : ℝ) + 1) ^ 2 * (0.367 : ℝ) ^ 5) * (0.367 : ℝ) ^ (5 * m) := by push_cast; rw [hp]; ring
        _ ≤ ((2 * (m + 2 : ℝ) + 1) ^ 2 * 0.1) * (0.367 : ℝ) ^ (5 * m) := mul_le_mul_of_nonneg_right hst (by positivity)
        _ = 0.1 * ((2 * ((m + 2 : ℕ) : ℝ) + 1) ^ 2 * (0.367 : ℝ) ^ (5 * m)) := by simp only [Nat.cast_add, Nat.cast_ofNat]; ring
        _ ≤ 0.1 * (25 * (0.1 : ℝ) ^ m) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 25 * (0.1 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  have hterm (k : ℕ) : (2 * (k + 2 : ℕ) + 1 : ℝ) ^ 2 * r0 ^ (2 * tri (k + 2 : ℕ)) ≤
      25 * (0.367 : ℝ) ^ 6 * (0.1 : ℝ) ^ k := by
    have htri : 2 * tri (k + 2 : ℕ) = (k + 2) * (k + 3) := two_mul_tri_nat (k + 2)
    rw [htri]
    have h1 : r0 ^ ((k + 2) * (k + 3)) ≤ (0.367 : ℝ) ^ 6 * (0.367 : ℝ) ^ (5 * k) := by
      have ha : r0 ^ ((k + 2) * (k + 3)) ≤ (0.367 : ℝ) ^ ((k + 2) * (k + 3)) :=
        pow_le_pow_left₀ r0_pos.le (by linarith [r0_lt_367]) _
      have hb : (0.367 : ℝ) ^ ((k + 2) * (k + 3)) ≤ (0.367 : ℝ) ^ (6 + 5 * k) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
      rw [pow_add] at hb
      exact ha.trans hb
    calc (2 * (k + 2 : ℕ) + 1 : ℝ) ^ 2 * r0 ^ ((k + 2) * (k + 3))
        ≤ (2 * (k + 2 : ℕ) + 1 : ℝ) ^ 2 * ((0.367 : ℝ) ^ 6 * (0.367 : ℝ) ^ (5 * k)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (0.367 : ℝ) ^ 6 * ((2 * (k + 2 : ℕ) + 1 : ℝ) ^ 2 * (0.367 : ℝ) ^ (5 * k)) := by ring
      _ ≤ (0.367 : ℝ) ^ 6 * (25 * (0.1 : ℝ) ^ k) := mul_le_mul_of_nonneg_left (hlin k) (by norm_num)
      _ = 25 * (0.367 : ℝ) ^ 6 * (0.1 : ℝ) ^ k := by ring
  have hs := (summable_nat_add_iff 2).mpr (summable_tail_poly 2)
  have hsum_bd := hs.tsum_le_tsum hterm
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (0.1 : ℝ) < 1)).mul_left _)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hsum_bd
  norm_num at hsum_bd
  exact (show (∑' k : ℕ, (2 * ((k + 2 : ℕ) : ℝ) + 1) ^ 2 * r0 ^ (2 * tri (k + 2 : ℕ))) =
    ∑' i : ℕ, (2 * ((i : ℝ) + 2) + 1) ^ 2 * r0 ^ (2 * tri ((i : ℤ) + 2)) by
      congr 1; funext k; simp only [Nat.cast_add, Nat.cast_ofNat]).trans_le (by linarith [hsum_bd])

lemma tsum_split_two {f : ℕ → ℝ} (hf : Summable f) :
    ∑' n : ℕ, f n = f 0 + f 1 + ∑' k : ℕ, f (k + 2) := by
  rw [hf.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hf).tsum_eq_zero_add]
  simp only [zero_add, add_assoc]

lemma norm_tail_le {f : ℕ → ℝ} {p : ℕ} {M : ℝ}
    (hb : ∀ k : ℕ, |f (k + 2)| ≤ (2 * ((k + 2 : ℕ) : ℝ) + 1) ^ p * r0 ^ (2 * tri (k + 2 : ℕ)))
    (hM : ∑' k : ℕ, (2 * ((k + 2 : ℕ) : ℝ) + 1) ^ p * r0 ^ (2 * tri (k + 2 : ℕ)) ≤ M) :
    |∑' k : ℕ, f (k + 2)| ≤ M := by
  have hs : Summable (fun k : ℕ => (2 * ((k + 2 : ℕ) : ℝ) + 1) ^ p * r0 ^ (2 * tri (k + 2 : ℕ))) :=
    (summable_nat_add_iff 2).mpr (summable_tail_poly p)
  have hf : Summable (fun k : ℕ => f (k + 2)) := hs.of_norm_bounded hb
  exact ((norm_tsum_le_tsum_norm hf.norm).trans (hf.norm.tsum_le_tsum hb hs)).trans hM

lemma t1Rd_zero_pos : 0 < t1Rd 0 := by
  unfold t1Rd
  have hs : Summable (fun n : ℕ => (-1 : ℝ) ^ (n + tri n) * r0 ^ (2 * tri n) * (2 * n + 1 : ℝ) * Real.cos ((2 * n + 1 : ℝ) * 0)) :=
    (summable_tail_poly 1).of_norm_bounded fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg r0_pos.le _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n + 1)]
      simp [mul_comm]
  rw [tsum_split_two hs]
  have h0 : (-1 : ℝ) ^ (0 + tri (0 : ℕ)) * r0 ^ (2 * tri (0 : ℕ)) * (2 * (0 : ℕ) + 1 : ℝ) * Real.cos ((2 * (0 : ℕ) + 1 : ℝ) * 0) = 1 := by
    simp [tri]
  have h1 : (-1 : ℝ) ^ (1 + tri (1 : ℕ)) * r0 ^ (2 * tri (1 : ℕ)) * (2 * (1 : ℕ) + 1 : ℝ) * Real.cos ((2 * (1 : ℕ) + 1 : ℝ) * 0) = 3 * r0 ^ 2 := by rw [show tri (1 : ℕ) = 1 by decide]; simp; ring
  have ht := norm_tail_le (p := 1)
    (f := fun n => (-1 : ℝ) ^ (n + tri n) * r0 ^ (2 * tri n) * (2 * n + 1 : ℝ) * Real.cos ((2 * n + 1 : ℝ) * 0))
    (fun k => by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg r0_pos.le _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((k + 2 : ℕ) : ℝ) + 1)]
      simp [mul_comm, pow_one])
    tail_bound_d1
  rw [h0, h1]
  have hpos : 0 < 2 * Real.exp (-Real.pi * imTau / 4) := by positivity
  exact mul_pos hpos (by nlinarith [r0_pos, r0_lt_367, (abs_le.mp ht).1])

lemma deriv_t1_zero_ne : deriv t1 0 ≠ 0 := by
  rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, deriv_t1_ofReal]
  exact_mod_cast t1Rd_zero_pos.ne'

lemma t2Rd_03_pos : 0 < t2Rd 0.3 := by
  unfold t2Rd
  have hs : Summable (fun n : ℕ => (-1 : ℝ) ^ (tri n + 1) * r0 ^ (2 * tri n) * (2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * 0.3)) :=
    (summable_tail_poly 1).of_norm_bounded fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg r0_pos.le _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n + 1)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (mul_nonneg (pow_nonneg r0_pos.le _) (by positivity))).trans_eq (by ring_nf)
  rw [tsum_split_two hs]
  have h0 : (-1 : ℝ) ^ (tri (0 : ℕ) + 1) * r0 ^ (2 * tri (0 : ℕ)) * (2 * (0 : ℕ) + 1 : ℝ) * Real.sin ((2 * (0 : ℕ) + 1 : ℝ) * 0.3) = -Real.sin 0.3 := by
    simp [tri]
  have h1 : (-1 : ℝ) ^ (tri (1 : ℕ) + 1) * r0 ^ (2 * tri (1 : ℕ)) * (2 * (1 : ℕ) + 1 : ℝ) * Real.sin ((2 * (1 : ℕ) + 1 : ℝ) * 0.3) = 3 * r0 ^ 2 * Real.sin 0.9 := by rw [show tri (1 : ℕ) = 1 by decide, show ((2 * (1 : ℕ) + 1 : ℝ) * 0.3) = 0.9 by norm_num]; ring
  have ht := norm_tail_le (p := 1)
    (f := fun n => (-1 : ℝ) ^ (tri n + 1) * r0 ^ (2 * tri n) * (2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * 0.3))
    (fun k => by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg r0_pos.le _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((k + 2 : ℕ) : ℝ) + 1)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (mul_nonneg (pow_nonneg r0_pos.le _) (by positivity))).trans_eq (by ring_nf))
    tail_bound_d1
  have hs03 : Real.sin 0.3 ≤ 0.2956 := by linarith [sin_le_taylor5 (by norm_num : (0 : ℝ) ≤ 0.3)]
  have hs09 : (0.7785 : ℝ) ≤ Real.sin 0.9 := by linarith [sin_ge_sub_cube_div_six (by norm_num : (0 : ℝ) ≤ 0.9)]
  have hr2 : (0.365 : ℝ) ^ 2 < r0 ^ 2 := by nlinarith [r0_gt_365]
  rw [h0, h1]
  exact mul_pos (by positivity) (by nlinarith [(abs_le.mp ht).1])

lemma t2Rd_05_neg : t2Rd 0.5 < 0 := by
  unfold t2Rd
  have hs : Summable (fun n : ℕ => (-1 : ℝ) ^ (tri n + 1) * r0 ^ (2 * tri n) * (2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * 0.5)) :=
    (summable_tail_poly 1).of_norm_bounded fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg r0_pos.le _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n + 1)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (mul_nonneg (pow_nonneg r0_pos.le _) (by positivity))).trans_eq (by ring_nf)
  rw [tsum_split_two hs]
  have h0 : (-1 : ℝ) ^ (tri (0 : ℕ) + 1) * r0 ^ (2 * tri (0 : ℕ)) * (2 * (0 : ℕ) + 1 : ℝ) * Real.sin ((2 * (0 : ℕ) + 1 : ℝ) * 0.5) = -Real.sin 0.5 := by
    simp [tri]
  have h1 : (-1 : ℝ) ^ (tri (1 : ℕ) + 1) * r0 ^ (2 * tri (1 : ℕ)) * (2 * (1 : ℕ) + 1 : ℝ) * Real.sin ((2 * (1 : ℕ) + 1 : ℝ) * 0.5) = 3 * r0 ^ 2 * Real.sin 1.5 := by rw [show tri (1 : ℕ) = 1 by decide, show ((2 * (1 : ℕ) + 1 : ℝ) * 0.5) = 1.5 by norm_num]; ring
  have ht := norm_tail_le (p := 1)
    (f := fun n => (-1 : ℝ) ^ (tri n + 1) * r0 ^ (2 * tri n) * (2 * n + 1 : ℝ) * Real.sin ((2 * n + 1 : ℝ) * 0.5))
    (fun k => by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg r0_pos.le _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((k + 2 : ℕ) : ℝ) + 1)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (mul_nonneg (pow_nonneg r0_pos.le _) (by positivity))).trans_eq (by ring_nf))
    tail_bound_d1
  have hs05 : (0.479 : ℝ) ≤ Real.sin 0.5 := by linarith [sin_ge_sub_cube_div_six (by norm_num : (0 : ℝ) ≤ 0.5)]
  have hs15 : Real.sin 1.5 ≤ 1 := Real.sin_le_one 1.5
  have hr2 : r0 ^ 2 < (0.367 : ℝ) ^ 2 := by nlinarith [r0_pos, r0_lt_367]
  rw [h0, h1]
  exact mul_neg_of_pos_of_neg (by positivity) (by nlinarith [(abs_le.mp ht).2])

lemma t2Rdd_neg_on {x : ℝ} (hx1 : 0.3 ≤ x) (hx2 : x ≤ 0.5) : t2Rdd x < 0 := by
  unfold t2Rdd
  have hs : Summable (fun n : ℕ => (-1 : ℝ) ^ (tri n + 1) * r0 ^ (2 * tri n) * (2 * n + 1 : ℝ) ^ 2 * Real.cos ((2 * n + 1 : ℝ) * x)) :=
    (summable_tail_poly 2).of_norm_bounded fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg r0_pos.le _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * n + 1 : ℝ) ^ 2)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (mul_nonneg (pow_nonneg r0_pos.le _) (by positivity))).trans_eq (by ring_nf)
  rw [tsum_split_two hs]
  have h0 : (-1 : ℝ) ^ (tri (0 : ℕ) + 1) * r0 ^ (2 * tri (0 : ℕ)) * (2 * (0 : ℕ) + 1 : ℝ) ^ 2 * Real.cos ((2 * (0 : ℕ) + 1 : ℝ) * x) = -Real.cos x := by
    simp [tri]
  have h1 : (-1 : ℝ) ^ (tri (1 : ℕ) + 1) * r0 ^ (2 * tri (1 : ℕ)) * (2 * (1 : ℕ) + 1 : ℝ) ^ 2 * Real.cos ((2 * (1 : ℕ) + 1 : ℝ) * x) = 9 * r0 ^ 2 * Real.cos (3 * x) := by rw [show tri (1 : ℕ) = 1 by decide, show ((2 * (1 : ℕ) + 1 : ℝ) * x) = 3 * x by ring]; ring
  have ht := norm_tail_le (p := 2)
    (f := fun n => (-1 : ℝ) ^ (tri n + 1) * r0 ^ (2 * tri n) * (2 * n + 1 : ℝ) ^ 2 * Real.cos ((2 * n + 1 : ℝ) * x))
    (fun k => by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg r0_pos.le _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * ((k + 2 : ℕ) : ℝ) + 1) ^ 2)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (mul_nonneg (pow_nonneg r0_pos.le _) (by positivity))).trans_eq (by ring_nf))
    tail_bound_d2
  have hpi : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hcx : (0.875 : ℝ) ≤ Real.cos x := by
    have h1' : Real.cos 0.5 ≤ Real.cos x :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hx2
    linarith [cos_ge_one_sub_sq_div_two 0.5]
  have hc3x : Real.cos (3 * x) ≤ 0.623 := by
    have h1' : Real.cos (3 * x) ≤ Real.cos 0.9 :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    linarith [cos_le_taylor4 (by norm_num : (0 : ℝ) ≤ 0.9)]
  have hr2 : r0 ^ 2 < (0.367 : ℝ) ^ 2 := by nlinarith [r0_pos, r0_lt_367]
  rw [h0, h1]
  exact mul_neg_of_pos_of_neg (by positivity) (by nlinarith [sq_nonneg r0, (abs_le.mp ht).2])

lemma exists_omega : ∃ w : ℝ, 0.3 < w ∧ w < 0.5 ∧ t2Rd w = 0 := by
  have hcont : ContinuousOn t2Rd (Icc 0.3 0.5) :=
    (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_t2Rd x).continuousAt).continuousOn
  have hmem : (0 : ℝ) ∈ Icc (t2Rd 0.5) (t2Rd 0.3) := ⟨t2Rd_05_neg.le, t2Rd_03_pos.le⟩
  obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc' (by norm_num : (0.3 : ℝ) ≤ 0.5) hcont hmem
  refine ⟨w, lt_of_le_of_ne hw_mem.1 ?_, lt_of_le_of_ne hw_mem.2 ?_, hw_eq⟩
  · rintro rfl; linarith [t2Rd_03_pos]
  · rintro rfl; linarith [t2Rd_05_neg]

def om : ℝ := exists_omega.choose

lemma om_gt : 0.3 < om := exists_omega.choose_spec.1
lemma om_lt : om < 0.5 := exists_omega.choose_spec.2.1
lemma om_lt_pi_div_four : om < Real.pi / 4 := by linarith [om_lt, Real.pi_gt_d4]
lemma t2Rd_om : t2Rd om = 0 := exists_omega.choose_spec.2.2
lemma deriv_t2_om : deriv t2 om = 0 := by rw [deriv_t2_ofReal, t2Rd_om]; simp
lemma t2Rdd_om_neg : t2Rdd om < 0 := t2Rdd_neg_on om_gt.le om_lt.le

lemma t2R_pos_of_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 0.5) : 0 < t2R x := by
  unfold t2R
  have hs : Summable (fun n : ℕ => (-1 : ℝ) ^ (tri n) * r0 ^ (2 * tri n) * Real.cos ((2 * n + 1 : ℝ) * x)) :=
    (summable_tail_poly 0).of_norm_bounded fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg r0_pos.le _)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (pow_nonneg r0_pos.le _)).trans_eq (by simp)
  rw [tsum_split_two hs]
  have h0 : (-1 : ℝ) ^ (tri (0 : ℕ)) * r0 ^ (2 * tri (0 : ℕ)) * Real.cos ((2 * (0 : ℕ) + 1 : ℝ) * x) = Real.cos x := by simp [tri]
  have h1 : (-1 : ℝ) ^ (tri (1 : ℕ)) * r0 ^ (2 * tri (1 : ℕ)) * Real.cos ((2 * (1 : ℕ) + 1 : ℝ) * x) = -r0 ^ 2 * Real.cos (3 * x) := by rw [show tri (1 : ℕ) = 1 by decide, show ((2 * (1 : ℕ) + 1 : ℝ) * x) = 3 * x by norm_num]; norm_num
  have ht := norm_tail_le (p := 0)
    (f := fun n => (-1 : ℝ) ^ (tri n) * r0 ^ (2 * tri n) * Real.cos ((2 * n + 1 : ℝ) * x))
    (fun k => by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg r0_pos.le _)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (pow_nonneg r0_pos.le _)).trans_eq (by simp))
    tail_bound_d0
  have hcx : (0.875 : ℝ) ≤ Real.cos x := by
    have : Real.cos 0.5 ≤ Real.cos x :=
      Real.strictAntiOn_cos.antitoneOn ⟨hx0, by linarith [Real.pi_gt_d4]⟩ ⟨by norm_num, by linarith [Real.pi_gt_d4]⟩ hx1
    linarith [cos_ge_one_sub_sq_div_two 0.5]
  have h1_bd : -r0 ^ 2 ≤ -r0 ^ 2 * Real.cos (3 * x) := by nlinarith [sq_nonneg r0, Real.cos_le_one (3 * x)]
  have hr2 : r0 ^ 2 < 0.14 := by nlinarith [r0_pos, r0_lt_367]
  rw [h0, h1]; exact mul_pos (by positivity) (by linarith [(abs_le.mp ht).1])

lemma t1R_pos_of_mem {x : ℝ} (hx1 : 0.3 ≤ x) (hx2 : x ≤ 1.0) : 0 < t1R x := by
  unfold t1R
  have hs : Summable (fun n : ℕ => (-1 : ℝ) ^ (n + tri n) * r0 ^ (2 * tri n) * Real.sin ((2 * n + 1 : ℝ) * x)) :=
    (summable_tail_poly 0).of_norm_bounded fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg r0_pos.le _)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (pow_nonneg r0_pos.le _)).trans_eq (by simp)
  rw [tsum_split_two hs]
  have h0 : (-1 : ℝ) ^ (0 + tri (0 : ℕ)) * r0 ^ (2 * tri (0 : ℕ)) * Real.sin ((2 * (0 : ℕ) + 1 : ℝ) * x) = Real.sin x := by simp [tri]
  have h1 : (-1 : ℝ) ^ (1 + tri (1 : ℕ)) * r0 ^ (2 * tri (1 : ℕ)) * Real.sin ((2 * (1 : ℕ) + 1 : ℝ) * x) = r0 ^ 2 * Real.sin (3 * x) := by rw [show tri (1 : ℕ) = 1 by decide, show ((2 * (1 : ℕ) + 1 : ℝ) * x) = 3 * x by norm_num]; norm_num
  have ht := norm_tail_le (p := 0)
    (f := fun n => (-1 : ℝ) ^ (n + tri n) * r0 ^ (2 * tri n) * Real.sin ((2 * n + 1 : ℝ) * x))
    (fun k => by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg r0_pos.le _)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (pow_nonneg r0_pos.le _)).trans_eq (by simp))
    tail_bound_d0
  have hsx : (0.295 : ℝ) ≤ Real.sin x := by
    have : Real.sin 0.3 ≤ Real.sin x :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_gt_d4], by linarith [Real.pi_gt_d4]⟩
        ⟨by linarith [Real.pi_gt_d4], by linarith [Real.pi_gt_d4]⟩ hx1
    linarith [sin_ge_sub_cube_div_six (by norm_num : (0 : ℝ) ≤ 0.3)]
  have h1_bd : -r0 ^ 2 ≤ r0 ^ 2 * Real.sin (3 * x) := by nlinarith [sq_nonneg r0, Real.neg_one_le_sin (3 * x)]
  have hr2 : r0 ^ 2 < 0.14 := by nlinarith [r0_pos, r0_lt_367]
  rw [h0, h1]; exact mul_pos (by positivity) (by linarith [(abs_le.mp ht).1])

lemma t2R_zero_pos : 0 < t2R 0 := t2R_pos_of_le le_rfl (by norm_num)
lemma t2R_om_pos : 0 < t2R om := t2R_pos_of_le (by linarith [om_gt]) om_lt.le
lemma t1R_om_pos : 0 < t1R om := t1R_pos_of_mem om_gt.le (by linarith [om_lt])
lemma t1R_two_om_pos : 0 < t1R (2 * om) := t1R_pos_of_mem (by linarith [om_gt]) (by linarith [om_lt])

lemma t1Rd_two_om_pos : 0 < t1Rd (2 * om) := by
  unfold t1Rd
  have hs : Summable (fun n : ℕ => (-1 : ℝ) ^ (n + tri n) * r0 ^ (2 * tri n) * (2 * n + 1 : ℝ) * Real.cos ((2 * n + 1 : ℝ) * (2 * om))) :=
    (summable_tail_poly 1).of_norm_bounded fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg r0_pos.le _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n + 1)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (mul_nonneg (pow_nonneg r0_pos.le _) (by positivity))).trans_eq (by ring_nf)
  rw [tsum_split_two hs]
  have h0 : (-1 : ℝ) ^ (0 + tri (0 : ℕ)) * r0 ^ (2 * tri (0 : ℕ)) * (2 * (0 : ℕ) + 1 : ℝ) * Real.cos ((2 * (0 : ℕ) + 1 : ℝ) * (2 * om)) = Real.cos (2 * om) := by simp [tri]
  have h1 : (-1 : ℝ) ^ (1 + tri (1 : ℕ)) * r0 ^ (2 * tri (1 : ℕ)) * (2 * (1 : ℕ) + 1 : ℝ) * Real.cos ((2 * (1 : ℕ) + 1 : ℝ) * (2 * om)) = 3 * r0 ^ 2 * Real.cos (6 * om) := by rw [show tri (1 : ℕ) = 1 by decide, show ((2 * (1 : ℕ) + 1 : ℝ) * (2 * om)) = 6 * om by ring]; ring
  have ht := norm_tail_le (p := 1)
    (f := fun n => (-1 : ℝ) ^ (n + tri n) * r0 ^ (2 * tri n) * (2 * n + 1 : ℝ) * Real.cos ((2 * n + 1 : ℝ) * (2 * om)))
    (fun k => by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg r0_pos.le _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((k + 2 : ℕ) : ℝ) + 1)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (mul_nonneg (pow_nonneg r0_pos.le _) (by positivity))).trans_eq (by ring_nf))
    tail_bound_d1
  have hc : (0.5 : ℝ) ≤ Real.cos (2 * om) := by
    have : Real.cos 1 ≤ Real.cos (2 * om) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith [om_gt], by linarith [om_lt, Real.pi_gt_d4]⟩
        ⟨by norm_num, by linarith [Real.pi_gt_d4]⟩ (by linarith [om_lt])
    linarith [cos_ge_one_sub_sq_div_two 1]
  have hr2 : r0 ^ 2 < 0.14 := by nlinarith [r0_pos, r0_lt_367]
  rw [h0, h1]
  exact mul_pos (by positivity) (by nlinarith [sq_nonneg r0, Real.neg_one_le_cos (6 * om), (abs_le.mp ht).1])

def R_om : ℝ := 2 * t2R om ^ 2 / (t1Rd 0 * t1R (2 * om))
def U_om : ℝ := -1 / R_om
def Up_om : ℝ := -t1Rd 0 / (2 * t2R om ^ 2) * t1Rd (2 * om)
def U1p_om : ℝ := t1Rd 0 ^ 2 / (2 * t2R om ^ 2)
def r1C : ℂ := (t1 om / t2 0) ^ 2
def r2C : ℂ := (t3 om / t4 0) ^ 2
def r3C : ℂ := (t4 om / t3 0) ^ 2
def s0 : ℝ := (t1R om / t2R 0) ^ 2
def U2C : ℂ := 2 * (U1p_om : ℂ) * (r1C + r2C + r3C)
def Q3C (s : ℂ) : ℂ := 2 * (U1p_om : ℂ) * (s - r1C) * (s - r2C) * (s - r3C)

lemma R_om_pos : 0 < R_om := div_pos (by positivity [t2R_om_pos]) (mul_pos t1Rd_zero_pos t1R_two_om_pos)
lemma U_om_neg : U_om < 0 := div_neg_of_neg_of_pos (by norm_num) R_om_pos
lemma U1p_om_pos : 0 < U1p_om := div_pos (by positivity [t1Rd_zero_pos]) (by positivity [t2R_om_pos])
lemma s0_pos : 0 < s0 := sq_pos_of_pos (div_pos t1R_om_pos t2R_zero_pos)

lemma t3_zero_ne : t3 0 ≠ 0 := by
  intro h; obtain ⟨m, n, heq⟩ := (t3_zero_iff 0).mp h
  have him := congrArg Complex.im heq
  simp [tau0, Complex.add_im, Complex.mul_im] at him
  have hp : (0 : ℝ) < Real.pi * imTau := mul_pos Real.pi_pos (by norm_num [imTau])
  have h0 : ((1 / 2 : ℝ) + (n : ℝ)) * (Real.pi * imTau) = 0 := by linarith
  have : (1 / 2 : ℝ) + (n : ℝ) = 0 := (mul_eq_zero.mp h0).resolve_right hp.ne'
  have : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast (by linarith : (2 * (n : ℝ) + 1) = 0)
  omega

lemma t4_zero_ne : t4 0 ≠ 0 := by
  intro h; obtain ⟨m, n, heq⟩ := (t4_zero_iff 0).mp h
  have him := congrArg Complex.im heq
  simp [tau0, Complex.add_im, Complex.mul_im] at him
  have hp : (0 : ℝ) < Real.pi * imTau := mul_pos Real.pi_pos (by norm_num [imTau])
  have h0 : ((1 / 2 : ℝ) + (n : ℝ)) * (Real.pi * imTau) = 0 := by linarith
  have : (1 / 2 : ℝ) + (n : ℝ) = 0 := (mul_eq_zero.mp h0).resolve_right hp.ne'
  have : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast (by linarith : (2 * (n : ℝ) + 1) = 0)
  omega

lemma t2_om_ne : t2 om ≠ 0 := by rw [t2_ofReal]; exact_mod_cast t2R_om_pos.ne'
lemma t2_zero_ne : t2 0 ≠ 0 := by rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, t2_ofReal]; exact_mod_cast t2R_zero_pos.ne'
lemma t1_2om_ne : t1 (2 * om) ≠ 0 := by
  rw [show (2 * (om : ℂ)) = ((2 * om : ℝ) : ℂ) by push_cast; rfl, t1_ofReal]; exact_mod_cast t1R_two_om_pos.ne'

lemma conj_r2C : starRingEnd ℂ r2C = r3C := by
  simp only [r2C, r3C, map_pow, map_div₀, conj_t3, conj_t4, conj_ofReal, map_zero]

lemma conj_r3C : starRingEnd ℂ r3C = r2C := by
  have := congrArg (starRingEnd ℂ) conj_r2C; simpa using this.symm

def U2_om : ℝ := U2C.re

lemma U2C_eq_re : U2C = (U2_om : ℂ) := by
  have hc : starRingEnd ℂ U2C = U2C := by
    simp only [U2C, map_mul, map_ofNat, conj_ofReal, map_add, r1C, map_pow, map_div₀, conj_t1, conj_t2,
      map_zero, conj_r2C, conj_r3C]
    ring
  apply Complex.ext
  · simp [U2_om]
  · have := congrArg Complex.im hc; simp only [Complex.conj_im, Complex.ofReal_im] at this ⊢; linarith

lemma wronskian_t1_t2_shift (z : ℂ) :
    (R_om : ℂ) * (deriv t1 (z - 3 * om / 2) * t1 (z + om / 2) - t1 (z - 3 * om / 2) * deriv t1 (z + om / 2)) =
      2 * t2 (z - om / 2) ^ 2 := by
  let A : ℂ → ℂ := fun w =>
    (R_om : ℂ) * (deriv t1 (w - 3 * om / 2) * t1 (w + om / 2) - t1 (w - 3 * om / 2) * deriv t1 (w + om / 2))
  let B : ℂ → ℂ := fun w => t2 (w - om / 2) ^ 2
  have hdt1 := differentiable_deriv_c differentiable_t1
  have hA_diff : Differentiable ℂ A := by
    dsimp [A]
    exact (((hdt1.comp (differentiable_id.sub_const _)).mul (differentiable_t1.comp (differentiable_id.add_const _))).sub
      ((differentiable_t1.comp (differentiable_id.sub_const _)).mul (hdt1.comp (differentiable_id.add_const _)))).const_mul _
  have hB_diff : Differentiable ℂ B := (differentiable_t2.comp (differentiable_id.sub_const _)).pow 2
  have hsh (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c w : ℂ) :
      HasDerivAt (fun u => f (u + c)) (deriv f (w + c)) w := by
    have hd : DifferentiableAt ℂ (fun u => f (u + c)) w :=
      (hf.comp (differentiable_id.add_const c)) w
    exact hd.hasDerivAt.congr_deriv (deriv_comp_add_const_c hf c w)
  have hdA (w : ℂ) : deriv A w =
      (R_om : ℂ) * (deriv (deriv t1) (w - 3 * om / 2) * t1 (w + om / 2) -
        t1 (w - 3 * om / 2) * deriv (deriv t1) (w + om / 2)) := by
    have h1a : HasDerivAt (fun u => deriv t1 (u - 3 * om / 2)) (deriv (deriv t1) (w - 3 * om / 2)) w := by
      simpa [sub_eq_add_neg] using hsh (deriv t1) hdt1 (-(3 * om / 2)) w
    have h1b : HasDerivAt (fun u => t1 (u + om / 2)) (deriv t1 (w + om / 2)) w :=
      hsh t1 differentiable_t1 (om / 2) w
    have h2a : HasDerivAt (fun u => t1 (u - 3 * om / 2)) (deriv t1 (w - 3 * om / 2)) w := by
      simpa [sub_eq_add_neg] using hsh t1 differentiable_t1 (-(3 * om / 2)) w
    have h2b : HasDerivAt (fun u => deriv t1 (u + om / 2)) (deriv (deriv t1) (w + om / 2)) w :=
      hsh (deriv t1) hdt1 (om / 2) w
    have htot : HasDerivAt A ((R_om : ℂ) * (deriv (deriv t1) (w - 3 * om / 2) * t1 (w + om / 2) -
        t1 (w - 3 * om / 2) * deriv (deriv t1) (w + om / 2))) w :=
      (((h1a.mul h1b).sub (h2a.mul h2b)).const_mul (R_om : ℂ)).congr_deriv (by ring)
    exact htot.deriv
  have hdB (w : ℂ) : deriv B w = 2 * t2 (w - om / 2) * deriv t2 (w - om / 2) := by
    have h1 : HasDerivAt (fun u => t2 (u - om / 2)) (deriv t2 (w - om / 2)) w := by
      simpa [sub_eq_add_neg] using hsh t2 differentiable_t2 (-(om / 2)) w
    exact ((h1.pow 2).congr_deriv (by ring)).deriv
  have hd2B (w : ℂ) : deriv (deriv B) w =
      2 * deriv t2 (w - om / 2) ^ 2 + 2 * t2 (w - om / 2) * deriv (deriv t2) (w - om / 2) := by
    rw [show deriv B = fun u => 2 * t2 (u - om / 2) * deriv t2 (u - om / 2) from funext hdB]
    have h1 : HasDerivAt (fun u => 2 * t2 (u - om / 2)) (2 * deriv t2 (w - om / 2)) w := by
      simpa [sub_eq_add_neg] using (hsh t2 differentiable_t2 (-(om / 2)) w).const_mul 2
    have h2 : HasDerivAt (fun u => deriv t2 (u - om / 2)) (deriv (deriv t2) (w - om / 2)) w := by
      simpa [sub_eq_add_neg] using hsh (deriv t2) (differentiable_deriv_c differentiable_t2) (-(om / 2)) w
    exact ((h1.mul h2).congr_deriv (by ring)).deriv
  have h1_per (w : ℂ) (hw : B w ≠ 0) : A (w + Real.pi) / B (w + Real.pi) = A w / B w := by
    have hA1 : A (w + Real.pi) = A w := by
      simp only [A, show w + Real.pi - 3 * om / 2 = (w - 3 * om / 2) + Real.pi by ring,
        show w + Real.pi + om / 2 = (w + om / 2) + Real.pi by ring,
        t1_add_pi, t1_deriv_add_pi]; ring
    have hB1 : B (w + Real.pi) = B w := by
      simp only [B, show w + Real.pi - om / 2 = (w - om / 2) + Real.pi by ring, t2_add_pi]; ring
    rw [hA1, hB1]
  have h2_per (w : ℂ) (hw : B w ≠ 0) : A (w + Real.pi * tau0) / B (w + Real.pi * tau0) = A w / B w := by
    have hA2 : A (w + Real.pi * tau0) = q0⁻¹ ^ 2 * exp (-4 * (w - om / 2) * I) * A w := by
      simp only [A, show w + Real.pi * tau0 - 3 * om / 2 = (w - 3 * om / 2) + Real.pi * tau0 by ring,
        show w + Real.pi * tau0 + om / 2 = (w + om / 2) + Real.pi * tau0 by ring,
        t1_add_pi_tau, t1_deriv_add_pi_tau]
      have he : exp (-2 * (w - 3 * om / 2) * I) * exp (-2 * (w + om / 2) * I) = exp (-4 * (w - om / 2) * I) := by
        rw [← exp_add]; congr 1; ring
      rw [← he]; ring
    have hB2 : B (w + Real.pi * tau0) = q0⁻¹ ^ 2 * exp (-4 * (w - om / 2) * I) * B w := by
      simp only [B, show w + Real.pi * tau0 - om / 2 = (w - om / 2) + Real.pi * tau0 by ring, t2_add_pi_tau]
      have he : exp (-2 * (w - om / 2) * I) * exp (-2 * (w - om / 2) * I) = exp (-4 * (w - om / 2) * I) := by
        rw [← exp_add]; congr 1; ring
      rw [← he]; ring
    have hne : q0⁻¹ ^ 2 * exp (-4 * (w - om / 2) * I) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (by simp [q0, r0_pos.ne']))) (exp_ne_zero _)
    rw [hA2, hB2, mul_div_mul_left _ _ hne]
  have hshift_zero (w : ℂ) (hb : B w = 0) :
      A w = 0 ∧ deriv A w = 0 ∧ deriv B w = 0 ∧ deriv (deriv B) w ≠ 0 := by
    have ht2z : t2 (w - om / 2) = 0 := eq_zero_of_pow_eq_zero hb
    obtain ⟨m, n, hmn⟩ := (t2_zero_iff (w - om / 2)).mp ht2z
    have hw_eq : w = Real.pi / 2 + om / 2 + (m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0) := by
      linear_combination hmn
    have hA_lat (k l : ℤ) (u : ℂ) :
        A (u + (k : ℂ) * Real.pi + (l : ℂ) * (Real.pi * tau0)) = 0 ↔ A u = 0 := by
      have hAp (u : ℂ) : A (u + Real.pi) = A u := by
        simp only [A, show u + Real.pi - 3 * om / 2 = (u - 3 * om / 2) + Real.pi by ring,
          show u + Real.pi + om / 2 = (u + om / 2) + Real.pi by ring, t1_add_pi, t1_deriv_add_pi]; ring
      have hAq (u : ℂ) : A (u + Real.pi * tau0) = q0⁻¹ ^ 2 * exp (-4 * (u - om / 2) * I) * A u := by
        simp only [A, show u + Real.pi * tau0 - 3 * om / 2 = (u - 3 * om / 2) + Real.pi * tau0 by ring,
          show u + Real.pi * tau0 + om / 2 = (u + om / 2) + Real.pi * tau0 by ring, t1_add_pi_tau, t1_deriv_add_pi_tau]
        have he : exp (-2 * (u - 3 * om / 2) * I) * exp (-2 * (u + om / 2) * I) = exp (-4 * (u - om / 2) * I) := by
          rw [← exp_add]; congr 1; ring
        rw [← he]; ring
      have hpi (u : ℂ) (r : ℤ) : A (u + (r : ℂ) * Real.pi) = A u := by
        induction r using Int.induction_on with
        | zero => simp
        | succ s ih => rw [show u + (((s : ℤ) + 1 : ℤ) : ℂ) * Real.pi = (u + (((s : ℤ) : ℂ) * Real.pi)) + Real.pi by push_cast; ring, hAp, ih]
        | pred s ih =>
          have h := hAp (u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * Real.pi)
          rw [show u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * Real.pi + Real.pi = u + ((-(s : ℤ) : ℤ) : ℂ) * Real.pi by push_cast; ring] at h
          exact h.symm.trans ih
      have htau (u : ℂ) (r : ℤ) : A (u + (r : ℂ) * (Real.pi * tau0)) = 0 ↔ A u = 0 := by
        induction r using Int.induction_on with
        | zero => simp
        | succ s ih =>
          rw [show u + (((s : ℤ) + 1 : ℤ) : ℂ) * (Real.pi * tau0) = (u + (((s : ℤ) : ℂ) * (Real.pi * tau0))) + Real.pi * tau0 by push_cast; ring, hAq]
          have hne : q0⁻¹ ^ 2 * exp (-4 * (u + (((s : ℤ) : ℂ) * (Real.pi * tau0)) - om / 2) * I) ≠ 0 :=
            mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (by simp [q0, r0_pos.ne']))) (exp_ne_zero _)
          exact (mul_eq_zero.trans (or_iff_right hne)).trans ih
        | pred s ih =>
          have h := hAq (u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0))
          rw [show u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0) + Real.pi * tau0 = u + ((-(s : ℤ) : ℤ) : ℂ) * (Real.pi * tau0) by push_cast; ring] at h
          have hne : q0⁻¹ ^ 2 * exp (-4 * (u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0) - om / 2) * I) ≠ 0 :=
            mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (by simp [q0, r0_pos.ne']))) (exp_ne_zero _)
          exact (mul_eq_zero.trans (or_iff_right hne)).symm.trans (by rw [← h]; exact ih)
      rw [htau, hpi]
    have hA0 : A (Real.pi / 2 + om / 2) = 0 := by
      simp only [A, show (Real.pi : ℂ) / 2 + om / 2 - 3 * om / 2 = -om + Real.pi / 2 by ring,
        show (Real.pi : ℂ) / 2 + om / 2 + om / 2 = om + Real.pi / 2 by ring,
        t1_add_pi_div_two, t1_deriv_add_pi_div_two, t2_neg, t2_deriv_neg, deriv_t2_om]
      ring
    have hdA0 : deriv A (Real.pi / 2 + om / 2) = 0 := by
      rw [hdA, show (Real.pi : ℂ) / 2 + om / 2 - 3 * om / 2 = -om + Real.pi / 2 by ring,
        show (Real.pi : ℂ) / 2 + om / 2 + om / 2 = om + Real.pi / 2 by ring,
        t1_add_pi_div_two, t1_add_pi_div_two, t1_deriv2_add_pi_div_two, t1_deriv2_add_pi_div_two,
        t2_neg, t2_deriv2_neg]
      ring
    have hAz : A w = 0 := by
      rw [hw_eq]; exact (hA_lat m n (Real.pi / 2 + om / 2)).mpr hA0
    have hdAz : deriv A w = 0 := by
      have hAp_d (u : ℂ) : deriv A (u + Real.pi) = deriv A u := by
        rw [← deriv_comp_add_const_c hA_diff Real.pi u]
        exact congrArg (fun f => deriv f u) (funext fun y => by
          simp only [A, show y + Real.pi - 3 * om / 2 = (y - 3 * om / 2) + Real.pi by ring,
            show y + Real.pi + om / 2 = (y + om / 2) + Real.pi by ring, t1_add_pi, t1_deriv_add_pi]; ring)
      have hAq_d (u : ℂ) (hau : A u = 0) :
          deriv A (u + Real.pi * tau0) = q0⁻¹ ^ 2 * exp (-4 * (u - om / 2) * I) * deriv A u := by
        have heq_f : (fun y => A (y + Real.pi * tau0)) =
            fun y => q0⁻¹ ^ 2 * exp (-4 * (y - om / 2) * I) * A y := funext fun y => by
          simp only [A, show y + Real.pi * tau0 - 3 * om / 2 = (y - 3 * om / 2) + Real.pi * tau0 by ring,
            show y + Real.pi * tau0 + om / 2 = (y + om / 2) + Real.pi * tau0 by ring, t1_add_pi_tau, t1_deriv_add_pi_tau]
          have he : exp (-2 * (y - 3 * om / 2) * I) * exp (-2 * (y + om / 2) * I) = exp (-4 * (y - om / 2) * I) := by
            rw [← exp_add]; congr 1; ring
          rw [← he]; ring
        rw [← deriv_comp_add_const_c hA_diff (Real.pi * tau0) u, heq_f]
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
            exact (hA_lat 0 1 _).mpr ih.1 |> fun h' => by simpa using h'
          refine ⟨hA_sh, ?_⟩
          rw [show u + (((s : ℤ) + 1 : ℤ) : ℂ) * (Real.pi * tau0) = (u + (((s : ℤ) : ℂ) * (Real.pi * tau0))) + Real.pi * tau0 by push_cast; ring,
            hAq_d _ ih.1]
          have hne : q0⁻¹ ^ 2 * exp (-4 * (u + (((s : ℤ) : ℂ) * (Real.pi * tau0)) - om / 2) * I) ≠ 0 :=
            mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (by simp [q0, r0_pos.ne']))) (exp_ne_zero _)
          exact (mul_eq_zero.trans (or_iff_right hne)).trans ih.2
        | pred s ih =>
          have hA_sh : A (u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0)) = 0 := by
            have := (hA_lat 0 1 (u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0))).mp
            apply this
            have heq_a : u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0) + ((0 : ℤ) : ℂ) * (Real.pi : ℂ) + ((1 : ℤ) : ℂ) * (Real.pi * tau0) =
                u + ((-(s : ℤ) : ℤ) : ℂ) * (Real.pi * tau0) := by push_cast; ring
            rw [heq_a]; exact ih.1
          refine ⟨hA_sh, ?_⟩
          have hd_sh := hAq_d (u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0)) hA_sh
          rw [show u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0) + Real.pi * tau0 = u + ((-(s : ℤ) : ℤ) : ℂ) * (Real.pi * tau0) by push_cast; ring] at hd_sh
          have hne : q0⁻¹ ^ 2 * exp (-4 * (u + ((-(s : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * tau0) - om / 2) * I) ≠ 0 :=
            mul_ne_zero (pow_ne_zero 2 (inv_ne_zero (by simp [q0, r0_pos.ne']))) (exp_ne_zero _)
          rw [← ih.2, hd_sh]; exact (mul_eq_zero.trans (or_iff_right hne)).symm
      rw [hw_eq]
      have hAm : A (Real.pi / 2 + om / 2 + (m : ℂ) * Real.pi) = 0 := by
        simpa using (hA_lat m 0 (Real.pi / 2 + om / 2)).mpr hA0
      exact (htau_d _ hAm n).2.mpr (by rw [hpi_d]; exact hdA0)
    have hdbz : deriv B w = 0 := by rw [hdB, ht2z, mul_zero, zero_mul]
    have hd2bz : deriv (deriv B) w ≠ 0 := by
      rw [hd2B, ht2z, mul_zero, zero_mul, add_zero]
      have ht2d_ne : deriv t2 (w - om / 2) ≠ 0 := by
        rw [hmn, show (Real.pi : ℂ) / 2 + (m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0) =
            (Real.pi : ℂ) / 2 + ((m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0)) by ring,
          show (Real.pi : ℂ) / 2 + ((m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0)) =
            ((m : ℂ) * Real.pi + (n : ℂ) * (Real.pi * tau0)) + Real.pi / 2 by ring,
          t2_deriv_add_pi_div_two, neg_ne_zero]
        exact (t1_deriv_eq_of_zero).mpr deriv_t1_zero_ne
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 ht2d_ne)
    exact ⟨hAz, hdAz, hdbz, hd2bz⟩
  have hB0 : B (-(om : ℂ) / 2) ≠ 0 := by
    dsimp [B]; rw [show -(om : ℂ) / 2 - om / 2 = -(om : ℂ) by ring, t2_neg]
    exact pow_ne_zero 2 t2_om_ne
  have hc0 : A (-(om : ℂ) / 2) / B (-(om : ℂ) / 2) = 2 := by
    have hA_val : A (-(om : ℂ) / 2) = (R_om : ℂ) * t1 (2 * om) * deriv t1 0 := by
      simp only [A, show -(om : ℂ) / 2 - 3 * om / 2 = -(2 * (om : ℂ)) by ring,
        show -(om : ℂ) / 2 + om / 2 = 0 by ring, t1_zero, t1_neg]; ring
    have hB_val : B (-(om : ℂ) / 2) = t2 om ^ 2 := by
      simp only [B, show -(om : ℂ) / 2 - om / 2 = -(om : ℂ) by ring, t2_neg]
    rw [hA_val, hB_val, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, deriv_t1_ofReal,
      show (2 * (om : ℂ)) = ((2 * om : ℝ) : ℂ) by push_cast; rfl, t1_ofReal, t2_ofReal]
    have ht1d : (t1Rd 0 : ℂ) ≠ 0 := by exact_mod_cast t1Rd_zero_pos.ne'
    have ht12 : (t1R (2 * om) : ℂ) ≠ 0 := by exact_mod_cast t1R_two_om_pos.ne'
    have ht2o : (t2R om : ℂ) ≠ 0 := by exact_mod_cast t2R_om_pos.ne'
    dsimp [R_om]; push_cast; field_simp [ht1d, ht12, ht2o]
  exact eq_of_double_zeros_div hA_diff hB_diff hshift_zero h1_per h2_per hB0 hc0 z

end Gromov.EqualMetrics.ThetaOmega
end
