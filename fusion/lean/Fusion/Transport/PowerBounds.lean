module

public import Fusion.Transport.Ribbon
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

variable {p : ℕ} {a b d R x y w : ℝ}

theorem angle_nonneg (ha : 0 < a) (hx : 0 ≤ x) : 0 ≤ angle a x :=
  arsinh_nonneg_iff.mpr (div_nonneg hx ha.le)

private theorem pair_identity (a d x : ℝ) :
    sinh (pair a d x) * cosh (pair a x d) = d / a := by
  have hp : pair a d x + pair a x d = angle a (d + x) := by
    rw [pair, pair, add_comm x d, show x - d = -(d - x) by ring, angle_neg]
    ring
  have hm : pair a d x - pair a x d = angle a (d - x) := by
    rw [pair, pair, add_comm x d, show x - d = -(d - x) by ring, angle_neg]
    ring
  have h₁ := congrArg sinh hp
  have h₂ := congrArg sinh hm
  rw [sinh_add, angle, sinh_arsinh, add_div] at h₁
  rw [sinh_sub, angle, sinh_arsinh, sub_div] at h₂
  linarith

theorem pair_le_angle (ha : 0 < a) (hd : 0 ≤ d) (x : ℝ) :
    pair a d x ≤ angle a d := by
  rw [← sinh_le_sinh, angle, sinh_arsinh, ← pair_identity a d x]
  exact le_mul_of_one_le_right (sinh_nonneg_iff.mpr (pair_nonneg ha hd)) (one_le_cosh _)

theorem pair_antitone (ha : 0 < a) (hd : 0 ≤ d) (hx : 0 ≤ x) (hxy : x ≤ y) :
    pair a d y ≤ pair a d x := by
  have h : cosh (pair a x d) ≤ cosh (pair a y d) := by
    rw [cosh_le_cosh, abs_of_nonneg (pair_nonneg ha hx),
      abs_of_nonneg (pair_nonneg ha (hx.trans hxy))]
    exact pair_mono ha hxy
  rw [← sinh_le_sinh, ← mul_le_mul_iff_left₀ (cosh_pos (pair a x d)), pair_identity]
  exact (mul_le_mul_of_nonneg_left h (sinh_nonneg_iff.mpr (pair_nonneg ha hd))).trans_eq
    (pair_identity a d y)

theorem signal_le_angle (p : ℕ) (b : ℝ) (ha : 0 < a) (hd : 0 ≤ d) :
    signal p a b d ≤ angle a d := by
  have hi := intervalIntegral.integral_mono_on (a := 0) (b := 1) (μ := volume) zero_le_one
    ((ribbon_continuous p a b d).intervalIntegrable _ _)
    (intervalIntegrable_const (c := angle a d))
    (fun t _ => pair_le_angle ha hd (b * t ^ p))
  simpa only [signal, intervalIntegral.integral_const, sub_zero, one_smul] using hi

theorem imbalance_le_one (p : ℕ) (ha : 0 < a) (hR : 0 < R) (hd : |d| ≤ R) :
    |imbalance p a R b d| ≤ 1 := by
  rw [abs_imbalance_eq p b d ha hR, imbalance, div_le_one (angle_pos ha hR)]
  exact (signal_le_angle p b ha (abs_nonneg d)).trans (angle_mono ha hd)

theorem transverse_le_grazing (ha : 0 < a) (hR : 0 < R) (hb : 0 ≤ b) (d : ℝ) :
    |imbalance 1 a R b d| ≤ |imbalance 2 a R b d| := by
  rw [abs_imbalance_eq 1 b d ha hR, abs_imbalance_eq 2 b d ha hR]
  refine div_le_div_of_nonneg_right ?_ (angle_pos ha hR).le
  refine intervalIntegral.integral_mono_on zero_le_one
    ((ribbon_continuous 1 a b |d|).intervalIntegrable _ _)
    ((ribbon_continuous 2 a b |d|).intervalIntegrable _ _) ?_
  intro t ht
  apply pair_antitone ha (abs_nonneg d) (mul_nonneg hb (sq_nonneg t))
  rw [pow_one]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one ht.1 ht.2 (by decide)) hb

theorem spread_exchange {f : ℝ → ℝ} (hf : Continuous f) (ho : ∀ t, f (-t) = -f t)
    (w d : ℝ) : w * spread f w d = d * spread f d w := by
  have mass (c u : ℝ) :
      c * spread f c u = (∫ t in u - c..u + c, f t) / 2 := by
    have hp : Continuous (fun t : ℝ => f (u + c * t)) := (hf.comp (continuous_const.add
      (continuous_const.mul continuous_id) : Continuous fun t : ℝ => u + c * t))
    have hm : Continuous (fun t : ℝ => f (u - c * t)) := (hf.comp (continuous_const.sub
      (continuous_const.mul continuous_id) : Continuous fun t : ℝ => u - c * t))
    unfold spread
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      (hp.intervalIntegrable _ _) (hm.intervalIntegrable _ _), ← mul_div_assoc, mul_add,
      ← smul_eq_mul, ← smul_eq_mul, intervalIntegral.smul_integral_comp_add_mul,
      intervalIntegral.smul_integral_comp_sub_mul, mul_zero, mul_one, sub_zero, add_zero,
      add_comm, intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have he (z : ℝ) : (∫ t in (0 : ℝ)..-z, f t) = ∫ t in (0 : ℝ)..z, f t := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := z) f
    simp only [ho, intervalIntegral.integral_neg, neg_zero] at h
    rw [intervalIntegral.integral_symm, ← h, neg_neg]
  rw [mass, mass, add_comm w d, ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (d - w) 0) (hf.intervalIntegrable 0 (d + w)),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (w - d) 0) (hf.intervalIntegrable 0 (d + w)),
    intervalIntegral.integral_symm (a := 0) (b := d - w),
    intervalIntegral.integral_symm (a := 0) (b := w - d), show w - d = -(d - w) by ring, he]

theorem transverse_exchange (a b d : ℝ) :
    b * signal 1 a b d = d * signal 1 a d b := by
  have hc : Continuous (angle a) := (continuous_id.div_const a).arsinh
  simpa only [signal, pow_one, pair, spread] using spread_exchange hc (angle_neg a) b d

private theorem transverse_core (ha : 0 < a) (hb : 0 ≤ b) (hd : 0 < d) (hbd : b ≤ d) :
    d / (b + d) * angle a (b + d) / 2 ≤ signal 1 a b d ∧
    signal 1 a b d ≤ 2 * (d / (b + d) * angle a (b + d)) := by
  have hsum : 0 < b + d := by positivity
  have hJ := angle_nonneg ha hsum.le
  have hone : d / (b + d) ≤ 1 := (div_le_one hsum).mpr (by linarith)
  have htwo : 1 ≤ 2 * (d / (b + d)) := by
    rw [← mul_div_assoc, le_div_iff₀ hsum]
    linarith
  constructor
  · have hi : (∫ _t in (0 : ℝ)..1, angle a (b + d) / 2) ≤ signal 1 a b d := by
      refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        ((ribbon_continuous 1 a b d).intervalIntegrable _ _) ?_
      intro t ht
      rw [pow_one]
      refine le_trans ?_ (pair_antitone ha hd.le (mul_nonneg hb ht.1)
        (mul_le_of_le_one_right hb ht.2))
      rw [pair, add_comm d b]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right
        (angle_nonneg ha (sub_nonneg.mpr hbd))) (by norm_num)
    rw [intervalIntegral.integral_const, sub_zero, one_smul] at hi
    exact (div_le_div_of_nonneg_right (mul_le_of_le_one_left hJ hone) (by norm_num)).trans hi
  · rw [← mul_assoc]
    exact (signal_le_angle 1 b ha hd.le).trans ((angle_mono ha (by linarith : d ≤ b + d)).trans
      (le_mul_of_one_le_left hJ htwo))

private theorem transverse_signal (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) :
    d / (b + d) * angle a (b + d) / 2 ≤ signal 1 a b d ∧
    signal 1 a b d ≤ 2 * (d / (b + d) * angle a (b + d)) := by
  rcases le_total b d with h | h
  · exact transverse_core ha hb.le (hb.trans_le h) h
  have ⟨hl, hu⟩ := transverse_core ha hd hb h
  rw [add_comm d b] at hl hu
  constructor
  · rw [← mul_le_mul_iff_right₀ hb, transverse_exchange]
    convert mul_le_mul_of_nonneg_left hl hd using 1
    ring
  · rw [← mul_le_mul_iff_right₀ hb, transverse_exchange]
    convert mul_le_mul_of_nonneg_left hu hd using 1
    ring

theorem transverse_bounds (ha : 0 < a) (hR : 0 < R) (hb : 0 < b) (d : ℝ) :
    transverse a R b d / 2 ≤ |imbalance 1 a R b d| ∧
    |imbalance 1 a R b d| ≤ 2 * transverse a R b d := by
  have ⟨hl, hu⟩ := transverse_signal ha hb (abs_nonneg d)
  rw [abs_imbalance_eq 1 b d ha hR, imbalance, transverse, div_right_comm, ← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right hl (angle_pos ha hR).le,
    div_le_div_of_nonneg_right hu (angle_pos ha hR).le⟩

private theorem pair_center (ha : 0 < a) (hd : 0 ≤ d) (hx : 0 ≤ x)
    (h : x ≤ (a + d) / 2) : angle a d / 2 ≤ pair a d x := by
  rcases le_total x d with hxd | hdx
  · rw [pair]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    exact (angle_mono ha (by linarith : d ≤ d + x)).trans
      (le_add_of_nonneg_right (angle_nonneg ha (sub_nonneg.mpr hxd)))
  have ht : x / a ≤ 1 := (div_le_one ha).mpr (by linarith)
  have hc : cosh (pair a x d) ≤ 2 := by
    refine le_trans (b := cosh (angle a x)) ?_ ?_
    · rw [cosh_le_cosh, abs_of_nonneg (pair_nonneg ha hx), abs_of_nonneg (angle_nonneg ha hx)]
      exact pair_le_angle ha hx d
    · rw [angle, cosh_arsinh]
      have hxt := div_nonneg hx ha.le
      exact sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hp := sinh_nonneg_iff.mpr (pair_nonneg (x := x) ha hd)
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm, ← sinh_le_sinh, sinh_two_mul,
    angle, sinh_arsinh, ← pair_identity a d x]
  calc
    _ ≤ sinh (pair a d x) * 2 := mul_le_mul_of_nonneg_left hc hp
    _ ≤ _ := by rw [mul_comm]; exact le_mul_of_one_le_right (by positivity) (one_le_cosh _)

private theorem pair_tail (ha : 0 < a) (hd : 0 ≤ d) (hx : 0 < x)
    (h : 2 * d ≤ x) : pair a d x ≤ 2 * d / x := by
  have hp := pair_nonneg (x := x) ha hd
  have hs := sinh_nonneg_iff.mpr hp
  have hratio : sinh (pair a d x) * x ≤ d * cosh (pair a d x) := by
    rw [← div_le_div_iff_of_pos_right ha, mul_div_assoc, mul_div_right_comm d,
      ← pair_identity a x d, ← pair_identity a d x]
    have hcos := cosh_pos (pair a d x)
    nlinarith only [mul_le_mul_of_nonneg_left (sinh_lt_cosh (pair a x d)).le
      (mul_nonneg hs hcos.le)]
  have hsmall : 2 * sinh (pair a d x) ≤ cosh (pair a d x) := by
    rw [← mul_le_mul_iff_left₀ hx]
    nlinarith only [hratio, mul_le_mul_of_nonneg_right h (cosh_pos (pair a d x)).le]
  have hc : cosh (pair a d x) ≤ 2 := by
    nlinarith [cosh_sq (pair a d x)]
  rw [le_div_iff₀ hx]
  nlinarith only [hratio, mul_le_mul_of_nonneg_left hc hd,
    mul_le_mul_of_nonneg_right (self_le_sinh_iff.mpr hp) hx.le]

private theorem layer_angle (ha : 0 < a) (hd : 0 ≤ d) : d ≤ (a + d) * angle a d := by
  have h : 0 < 1 + d / a := by positivity
  have hk : 1 + d / a ≤ d / a + √(1 + (d / a) ^ 2) := by
    have := Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ 1 + (d / a) ^ 2)
    linarith [this.mpr (by nlinarith : (1 : ℝ)^2 ≤ 1 + (d / a)^2)]
  rw [← div_le_iff₀' (by positivity : 0 < a + d)]
  calc
    d / (a + d) = 1 - (1 + d / a)⁻¹ := by field_simp; ring
    _ ≤ _ := (one_sub_inv_le_log_of_pos h).trans (log_le_log h hk)

private theorem inner_mass {k : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d)
    (hk : 0 ≤ k) (hk₁ : k ≤ 1) (hk₂ : b * k ^ 2 ≤ a + d) :
    angle a d * k / 4 ≤ signal 2 a b d := by
  have hc := ribbon_continuous 2 a b d
  have hi : (∫ _t in (0 : ℝ)..k / 2, angle a d / 2) ≤
      ∫ t in (0 : ℝ)..k / 2, pair a d (b * t ^ 2) := by
    refine intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const
      (hc.intervalIntegrable _ _) ?_
    intro t ht
    apply pair_center ha hd (mul_nonneg hb.le (sq_nonneg t))
    have ht₂ : t ^ 2 ≤ (k / 2) ^ 2 := pow_le_pow_left₀ ht.1 ht.2 _
    nlinarith only [mul_le_mul_of_nonneg_left ht₂ hb.le, hk₂, ha, hd]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  unfold signal
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (k / 2))
    (hc.intervalIntegrable _ 1)]
  have hp : 0 ≤ ∫ t in k / 2..1, pair a d (b * t ^ 2) :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) (fun _ => pair_nonneg ha hd)
  linarith

private theorem outer_mass {k : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d)
    (hk : 0 < k) (hk₁ : 2 * k ≤ 1) (hk₂ : b * k ^ 2 = a + d) :
    (∫ t in 2 * k..1, pair a d (b * t ^ 2)) ≤ k * angle a d := by
  have hn : (0 : ℝ) ∉ Set.uIcc (2 * k) 1 := by
    rw [Set.uIcc_of_le hk₁]
    exact fun h => (by linarith [h.1])
  have hi : (∫ t in 2 * k..1, pair a d (b * t ^ 2)) ≤
      ∫ t in 2 * k..1, 2 * d / b * t ^ (-2 : ℤ) := by
    refine intervalIntegral.integral_mono_on hk₁ ((ribbon_continuous 2 a b d).intervalIntegrable _ _)
      ((intervalIntegral.intervalIntegrable_zpow (.inr hn)).const_mul _) ?_
    intro t ht
    have ht₀ : 0 < t := by linarith [ht.1]
    have ht₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * k) ht.1 2
    have hu : 2 * d ≤ b * t ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left ht₂ hb.le, hk₂, ha, hd]
    refine (pair_tail ha hd (by positivity) hu).trans_eq ?_
    rw [zpow_neg, zpow_ofNat]
    field_simp
  rw [intervalIntegral.integral_const_mul, integral_zpow (.inr ⟨by norm_num, hn⟩),
    show (-2 : ℤ) + 1 = -1 by decide, zpow_neg_one, zpow_neg_one] at hi
  push_cast at hi
  refine hi.trans ?_
  calc
    _ ≤ 2 * d / b * (2 * k)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      norm_num
      linarith
    _ = d / (b * k) := by field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity : 0 < b * k)]
      convert layer_angle ha hd using 1
      rw [← hk₂]
      ring

private theorem grazing_signal (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) :
    angle a d * min 1 (√((a + d) / b)) / 4 ≤ signal 2 a b d ∧
    signal 2 a b d ≤ 3 * (angle a d * min 1 (√((a + d) / b))) := by
  let k := min 1 (√((a + d) / b))
  have hk : 0 < k := lt_min zero_lt_one (sqrt_pos_of_pos (by positivity))
  have hk₁ : k ≤ 1 := min_le_left _ _
  have hs : b * √((a + d) / b) ^ 2 = a + d := by
    rw [sq_sqrt (by positivity), mul_div_cancel₀ _ hb.ne']
  have hk₂ : b * k ^ 2 ≤ a + d :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.le (min_le_right _ _) 2) hb.le).trans_eq hs
  refine ⟨inner_mass ha hb hd hk.le hk₁ hk₂, ?_⟩
  change signal 2 a b d ≤ 3 * (angle a d * k)
  rcases le_total 1 (2 * k) with h | h
  · refine (signal_le_angle 2 b ha hd).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left h (angle_nonneg ha hd), angle_nonneg ha hd]
  have hke : k = √((a + d) / b) := by
    refine min_eq_right ?_
    by_contra! hbad
    have hone : k = 1 := min_eq_left hbad.le
    linarith
  have hc := ribbon_continuous 2 a b d
  have hhead : (∫ t in (0 : ℝ)..2 * k, pair a d (b * t ^ 2)) ≤
      ∫ _t in (0 : ℝ)..2 * k, angle a d :=
    intervalIntegral.integral_mono_on (by positivity) (hc.intervalIntegrable _ _)
      intervalIntegrable_const (fun t _ => pair_le_angle ha hd (b * t ^ 2))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hhead
  unfold signal
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (2 * k))
    (hc.intervalIntegrable _ 1)]
  have htail := outer_mass ha hb hd hk h (by rw [hke, hs])
  linarith

theorem grazing_bounds (ha : 0 < a) (hR : 0 < R) (hb : 0 < b) (d : ℝ) :
    grazing a R b d / 4 ≤ |imbalance 2 a R b d| ∧
    |imbalance 2 a R b d| ≤ 3 * grazing a R b d := by
  have ⟨hl, hu⟩ := grazing_signal ha hb (abs_nonneg d)
  rw [abs_imbalance_eq 2 b d ha hR, imbalance, grazing, div_right_comm, ← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right hl (angle_pos ha hR).le,
    div_le_div_of_nonneg_right hu (angle_pos ha hR).le⟩

theorem ribbon_bounds : RibbonTarget := by
  intro a R b d ha hR hb
  have ⟨ht, ht'⟩ := transverse_bounds ha hR hb d
  have ⟨hg, hg'⟩ := grazing_bounds ha hR hb d
  exact ⟨ht, ht', hg, hg', transverse_le_grazing ha hR hb.le d,
    fun p h => imbalance_le_one p ha hR (by linarith),
    fun _ _ h => abs_imbalance_mono ha hR h⟩

end Fusion.Transport
