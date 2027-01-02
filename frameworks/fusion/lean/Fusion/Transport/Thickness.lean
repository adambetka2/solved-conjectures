module

public import Fusion.Transport.PowerBounds

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

variable {p : ℕ} {a R b w d e : ℝ}

theorem thick_exchange (p : ℕ) (a R b w d : ℝ) :
    w * thick p a R b w d = d * thick p a R b d w :=
  spread_exchange (imbalance_continuous p a R b) (imbalance_neg p a R b) w d

theorem thick_neg (p : ℕ) (a R b w d : ℝ) :
    thick p a R b w (-d) = -thick p a R b w d := by
  unfold thick spread
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [show -d + w * t = -(d - w * t) by ring, show -d - w * t = -(d + w * t) by ring,
    imbalance_neg, imbalance_neg]
  ring

theorem thick_zero (p : ℕ) (a R b w : ℝ) : thick p a R b w 0 = 0 := by
  have h := thick_neg p a R b w 0
  rw [neg_zero] at h
  linarith

theorem thick_continuous (p : ℕ) (a R b w : ℝ) : Continuous (thick p a R b w) := by
  have hc := imbalance_continuous p a R b
  have h : Continuous (Function.uncurry (fun d t : ℝ =>
      (imbalance p a R b (d + w * t) + imbalance p a R b (d - w * t)) / 2)) :=
    ((hc.comp (continuous_fst.add (continuous_const.mul continuous_snd))).add
      (hc.comp (continuous_fst.sub (continuous_const.mul continuous_snd)))).div_const 2
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) h 0 1

private theorem broad_integrable (p : ℕ) (a R b w d : ℝ) :
    IntervalIntegrable (fun t => (imbalance p a R b (d + w * t) +
      imbalance p a R b (d - w * t)) / 2) volume 0 1 := by
  have hc := imbalance_continuous p a R b
  exact (((hc.comp (continuous_const.add (continuous_const.mul continuous_id))).add
    (hc.comp (continuous_const.sub (continuous_const.mul continuous_id)))).div_const 2).intervalIntegrable _ _

theorem thick_mono (p : ℕ) (b w : ℝ) (ha : 0 < a) (hR : 0 < R) :
    Monotone (thick p a R b w) := by
  intro d e h
  have hm := imbalance_mono p b ha hR
  refine intervalIntegral.integral_mono_on zero_le_one
    (broad_integrable p a R b w d) (broad_integrable p a R b w e) fun t _ => ?_
  exact div_le_div_of_nonneg_right
    (add_le_add (hm (add_le_add_left h _)) (hm (sub_le_sub_right h _))) (by norm_num)

theorem thick_nonneg (ha : 0 < a) (hR : 0 < R) (hd : 0 ≤ d) :
    0 ≤ thick p a R b w d :=
  (thick_zero p a R b w).symm.le.trans (thick_mono p b w ha hR hd)

theorem abs_thick_eq (p : ℕ) (b w d : ℝ) (ha : 0 < a) (hR : 0 < R) :
    |thick p a R b w d| = thick p a R b w |d| := by
  rcases le_total 0 d with hd | hd
  · rw [abs_of_nonneg hd, abs_of_nonneg (thick_nonneg ha hR hd)]
  · rw [abs_of_nonpos hd, ← abs_neg, ← thick_neg, abs_of_nonneg
      (thick_nonneg ha hR (neg_nonneg.mpr hd))]

theorem abs_thick_mono (ha : 0 < a) (hR : 0 < R) (h : |d| ≤ |e|) :
    |thick p a R b w d| ≤ |thick p a R b w e| := by
  rw [abs_thick_eq p b w d ha hR, abs_thick_eq p b w e ha hR]
  exact thick_mono p b w ha hR h

theorem thick_le_one (p : ℕ) (ha : 0 < a) (hR : 0 < R) (hw : 0 ≤ w)
    (hd : |d| + w ≤ R) : |thick p a R b w d| ≤ 1 := by
  rw [abs_thick_eq p b w d ha hR]
  have hi : thick p a R b w |d| ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (broad_integrable p a R b w |d|) intervalIntegrable_const fun t ht => ?_
    have hw₁ := mul_le_of_le_one_right hw ht.2
    have hw₀ := mul_nonneg hw ht.1
    have hu : imbalance p a R b R ≤ 1 :=
      (le_abs_self _).trans (imbalance_le_one p ha hR (abs_of_pos hR).le)
    have hm := imbalance_mono p b ha hR
    have hp := hm (by linarith : |d| + w * t ≤ R)
    have hn := hm (by linarith : |d| - w * t ≤ R)
    linarith
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using hi

theorem thick_reduction (p : ℕ) (b d : ℝ) (ha : 0 < a) (hR : 0 < R) (hw : 0 < w) :
    |thick p a R b w d| = |d| / max w |d| * thick p a R b (min w |d|) (max w |d|) := by
  rw [abs_thick_eq p b w d ha hR]
  rcases le_total w |d| with h | h
  · rw [max_eq_right h, min_eq_left h, div_self (hw.trans_le h).ne', one_mul]
  · rw [max_eq_left h, min_eq_right h, div_mul_eq_mul_div, ← thick_exchange,
      mul_div_cancel_left₀ _ hw.ne']

private theorem thick_core (p : ℕ) (b : ℝ) (ha : 0 < a) (hR : 0 < R)
    (hw : 0 ≤ w) (hd : w ≤ d) :
    imbalance p a R b d / 2 ≤ thick p a R b w d ∧
    thick p a R b w d ≤ imbalance p a R b (2 * d) ∧
    (0 ≤ b → thick 1 a R b w d ≤ thick 2 a R b w d) := by
  have hm := imbalance_mono p b ha hR
  constructor
  · have hi : (∫ _t in (0 : ℝ)..1, imbalance p a R b d / 2) ≤ thick p a R b w d := by
      refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        (broad_integrable p a R b w d) fun t ht => ?_
      have hw₁ := mul_le_of_le_one_right hw ht.2
      have hw₀ := mul_nonneg hw ht.1
      have hp := hm (by linarith : d ≤ d + w * t)
      have hn := imbalance_nonneg (p := p) (b := b) ha hR (by linarith : 0 ≤ d - w * t)
      linarith
    simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using hi
  constructor
  · have hi : thick p a R b w d ≤ ∫ _t in (0 : ℝ)..1, imbalance p a R b (2 * d) := by
      refine intervalIntegral.integral_mono_on zero_le_one (broad_integrable p a R b w d)
        intervalIntegrable_const fun t ht => ?_
      have hw₁ := mul_le_of_le_one_right hw ht.2
      have hw₀ := mul_nonneg hw ht.1
      have hp := hm (by linarith : d + w * t ≤ 2 * d)
      have hn := hm (by linarith : d - w * t ≤ 2 * d)
      linarith
    simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using hi
  · intro hb
    have hc (z : ℝ) (hz : 0 ≤ z) : imbalance 1 a R b z ≤ imbalance 2 a R b z := by
      have h := transverse_le_grazing ha hR hb z
      rwa [abs_imbalance_eq 1 b z ha hR, abs_imbalance_eq 2 b z ha hR, abs_of_nonneg hz] at h
    refine intervalIntegral.integral_mono_on zero_le_one (broad_integrable 1 a R b w d)
      (broad_integrable 2 a R b w d) fun t ht => ?_
    have hw₁ := mul_le_of_le_one_right hw ht.2
    have hw₀ := mul_nonneg hw ht.1
    exact div_le_div_of_nonneg_right
      (add_le_add (hc _ (by linarith)) (hc _ (by linarith))) (by norm_num)

theorem thick_bounds (p : ℕ) (b d : ℝ) (ha : 0 < a) (hR : 0 < R) (hw : 0 < w) :
    let ρ := max w |d|
    |d| / ρ * imbalance p a R b ρ / 2 ≤ |thick p a R b w d| ∧
    |thick p a R b w d| ≤ |d| / ρ * imbalance p a R b (2 * ρ) := by
  have ⟨hl, hu, _⟩ := thick_core p b ha hR (le_min hw.le (abs_nonneg d))
    (min_le_max : min w |d| ≤ max w |d|)
  have hp := div_nonneg (abs_nonneg d) (hw.le.trans (le_max_left w |d|))
  dsimp only
  rw [thick_reduction p b d ha hR hw, mul_div_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hl hp, mul_le_mul_of_nonneg_left hu hp⟩

theorem thick_order (ha : 0 < a) (hR : 0 < R) (hb : 0 ≤ b) (hw : 0 < w) (d : ℝ) :
    |thick 1 a R b w d| ≤ |thick 2 a R b w d| := by
  have ho := (thick_core 1 b ha hR (le_min hw.le (abs_nonneg d))
    (min_le_max : min w |d| ≤ max w |d|)).2.2 hb
  rw [thick_reduction 1 b d ha hR hw, thick_reduction 2 b d ha hR hw]
  exact mul_le_mul_of_nonneg_left ho (div_nonneg (abs_nonneg d) (hw.le.trans (le_max_left w |d|)))

private theorem angle_double (ha : 0 < a) (hd : 0 ≤ d) :
    angle a (2 * d) ≤ 2 * angle a d := by
  have h := pair_le_angle ha hd d
  rw [pair, sub_self, ← two_mul, show angle a 0 = 0 by simp [angle]] at h
  linarith

private theorem transverse_double (ha : 0 < a) (hR : 0 < R) (hb : 0 < b) (hd : 0 < d) :
    imbalance 1 a R b (2 * d) ≤ 4 * transverse a R b d := by
  rw [imbalance, transverse, abs_of_pos hd, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (angle_pos ha hR).le
  have hsum : 0 < b + d := by positivity
  have hJ := angle_nonneg ha hsum.le
  rcases le_total b d with h | h
  · have hcoeff : 2 ≤ 4 * (d / (b + d)) := by
      rw [← mul_div_assoc, le_div_iff₀ hsum]
      linarith
    rw [← mul_assoc]
    exact (signal_le_angle 1 b ha (by positivity : 0 ≤ 2 * d)).trans
      ((angle_double ha hd.le).trans (mul_le_mul hcoeff (angle_mono ha (by linarith : d ≤ b + d))
        (angle_nonneg ha hd.le) (by positivity)))
  · have hcoeff : (2 * d) / b ≤ 4 * (d / (b + d)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hb hsum]
      nlinarith
    rw [← mul_assoc]
    have hswap : signal 1 a b (2 * d) = 2 * d / b * signal 1 a (2 * d) b := by
      rw [div_mul_eq_mul_div, ← transverse_exchange, mul_div_cancel_left₀ _ hb.ne']
    rw [hswap]
    exact (mul_le_mul_of_nonneg_left (signal_le_angle 1 (2 * d) ha hb.le) (by positivity :
      0 ≤ 2 * d / b)).trans (mul_le_mul hcoeff (angle_mono ha (by linarith : b ≤ b + d))
        (angle_nonneg ha hb.le) (by positivity))

private theorem grazing_double (ha : 0 < a) (hR : 0 < R) (hb : 0 < b) (hd : 0 < d) :
    imbalance 2 a R b (2 * d) ≤ 9 * grazing a R b d := by
  refine (le_abs_self _).trans ((grazing_bounds ha hR hb (2 * d)).2.trans ?_)
  rw [grazing, grazing, abs_of_pos hd, abs_of_pos (by positivity : 0 < 2 * d),
    ← mul_div_assoc, ← mul_div_assoc]
  have hroot :
      min 1 (√((a + 2 * d) / b)) ≤ 3 / 2 * min 1 (√((a + d) / b)) := by
    rcases le_total 1 (√((a + d) / b)) with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by norm_num)
    rw [min_eq_right h]
    refine (min_le_right _ _).trans (sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    rw [mul_pow, sq_sqrt (by positivity)]
    field_simp
    linarith
  refine div_le_div_of_nonneg_right ?_ (angle_pos ha hR).le
  have hJ := angle_nonneg ha hd.le
  have hnum := mul_le_mul (angle_double ha hd.le) hroot
    (by positivity) (by positivity)
  linarith

theorem thickness_bounds : ThicknessTarget := by
  intro a R b w d ha hR hb hw
  let ρ := max w |d|
  have hρ : 0 < ρ := hw.trans_le (le_max_left _ _)
  have hc : 0 ≤ |d| / ρ := by positivity
  have ht := (transverse_bounds ha hR hb ρ).1
  have hg := (grazing_bounds ha hR hb ρ).1
  rw [abs_of_nonneg (imbalance_nonneg ha hR hρ.le)] at ht hg
  have ⟨hl,hu⟩ := thick_bounds 1 b d ha hR hw
  have ⟨hl',hu'⟩ := thick_bounds 2 b d ha hR hw
  refine ⟨fun p => ⟨thick_exchange p a R b w d, (thick_bounds p b d ha hR hw).1,
    (thick_bounds p b d ha hR hw).2, fun h => thick_le_one p ha hR hw.le (by linarith)⟩,
    thick_order ha hR hb.le hw d, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ hl
    change |d| / ρ * transverse a R b ρ / 4 ≤ |d| / ρ * imbalance 1 a R b ρ / 2
    linarith only [mul_le_mul_of_nonneg_left ht hc]
  · refine hu.trans ?_
    change |d| / ρ * imbalance 1 a R b (2 * ρ) ≤ 4 * (|d| / ρ * transverse a R b ρ)
    linarith only [mul_le_mul_of_nonneg_left (transverse_double ha hR hb hρ) hc]
  · refine le_trans ?_ hl'
    change |d| / ρ * grazing a R b ρ / 8 ≤ |d| / ρ * imbalance 2 a R b ρ / 2
    linarith only [mul_le_mul_of_nonneg_left hg hc]
  · refine hu'.trans ?_
    change |d| / ρ * imbalance 2 a R b (2 * ρ) ≤ 9 * (|d| / ρ * grazing a R b ρ)
    linarith only [mul_le_mul_of_nonneg_left (grazing_double ha hR hb hρ) hc]

end Fusion.Transport
