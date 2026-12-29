module

public import Fusion.Geometry.Broadening

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Source

open Transport Set MeasureTheory

variable {c : Cell} {ρ h k b a v : ℝ} {p : ℕ}

def strip (a h : ℝ) : ℝ → ℝ := (Icc a (a + h)).indicator (fun _ => 1)

theorem strip_nonneg (a h t : ℝ) : 0 ≤ strip a h t :=
  indicator_nonneg (fun _ _ => zero_le_one) t

theorem strip_finite (a h : ℝ) : IntervalIntegrable (strip a h) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    ((integrableOn_const (C := (1 : ℝ)) (μ := volume) (s := Ioc (0 : ℝ) 1) (by finiteness)).indicator measurableSet_Icc)

theorem strip_le (a : ℝ) (hh : 0 ≤ h) :
    (∫ t in (0 : ℝ)..1, strip a h t) ≤ h := by
  rw [intervalIntegral.integral_of_le zero_le_one, strip, setIntegral_indicator measurableSet_Icc,
    setIntegral_const, smul_eq_mul, mul_one]
  refine (measureReal_mono inter_subset_right).trans ?_
  rw [Real.volume_real_Icc, add_sub_cancel_left, max_eq_left hh]

theorem ribbon_strip (hp : 0 < p) (hh : 0 < h) (hk : 0 < k) (hv : 2 * k ≤ |v| * h ^ p)
    (a : ℝ) : ∃ z, ∀ t ∈ Icc (0 : ℝ) 1, |a + v * t ^ p| ≤ k → strip z h t = 1 := by
  let T := Icc (0 : ℝ) 1 ∩ {t | |a + v * t ^ p| ≤ k}
  have hc : IsCompact T :=
    isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)
  by_cases hn : T.Nonempty
  · obtain ⟨z, hz⟩ := hc.exists_isLeast hn
    refine ⟨z, ?_⟩
    intro t ht hb
    have hzt : z ≤ t := hz.2 ⟨ht, hb⟩
    have hgap : |v * (t ^ p - z ^ p)| ≤ 2 * k := by
      rw [show v * (t ^ p - z ^ p) = (a + v * t ^ p) - (a + v * z ^ p) by ring, two_mul]
      exact (abs_sub _ _).trans (add_le_add hb hz.1.2)
    have hz₀ : 0 ≤ z := hz.1.1.1
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hz₀ hzt p))] at hgap
    have hu : t ≤ z + h := by
      by_contra! hlt
      have hv₀ := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hv) (pow_nonneg hh.le _)
      have h₀ := pow_add_pow_le hz₀ hh.le hp.ne'
      have h₁ := pow_lt_pow_left₀ hlt (add_nonneg hz₀ hh.le) hp.ne'
      have h₂ := mul_lt_mul_of_pos_left (show h ^ p < t ^ p - z ^ p by linarith) hv₀
      linarith
    exact indicator_of_mem (show t ∈ Icc z (z + h) from ⟨hzt, hu⟩) (fun _ => (1 : ℝ))
  · exact ⟨0, fun t ht hb => False.elim (hn ⟨t, ht, hb⟩)⟩

theorem ribbon_one (hρ : 0 < ρ) (hh : 0 < h) (hp : 0 < p) (hk : 0 < k)
    (hv : 2 * k ≤ |v| * h ^ p) (hs : 2 * ρ ≤ (|c.c| - |c.m| * (c.w + c.b)) * k)
    (ha : |a - c.d| + |v| ≤ c.w + c.b) :
    (∫ t in (0 : ℝ)..1, weight c ρ (a + v * t ^ p)) ≤ h := by
  obtain ⟨z, hz⟩ := ribbon_strip hp hh hk hv a
  have hc := weight_cont c ρ
  apply le_trans _ (strip_le z hh.le)
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _) (strip_finite z h) ?_
  intro t ht
  rcases le_total |a + v * t ^ p| k with hu | hu
  · rw [hz t ht hu]
    exact max_le zero_le_one (min_le_left _ _)
  have he : |(a + v * t ^ p) - c.d| ≤ c.w + c.b := by
    rw [show a + v * t ^ p - c.d = (a - c.d) + v * t ^ p by ring]
    refine (abs_add_le _ _).trans ((add_le_add_right ?_ _).trans ha)
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht.1 _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht.1 ht.2)
  have hY : |c.c| - |c.m| * (c.w + c.b) ≤ |c.sourceY (a + v * t ^ p)| := by
    have he' := mul_le_mul_of_nonneg_left he (abs_nonneg c.m)
    rw [← abs_mul] at he'
    unfold Cell.sourceY
    linarith [abs_sub_abs_le_abs_sub c.c (c.m * (a + v * t ^ p - c.d))]
  rw [weight_zero hρ (by
    rw [abs_mul, mul_comm |a + v * t ^ p|]
    exact hs.trans (mul_le_mul hY hu hk.le (abs_nonneg _)))]
  exact strip_nonneg _ _ _

theorem ribbon_two (hρ : 0 < ρ) (hh : 0 < h) (hp : 0 < p) (hk : 0 < k)
    (hv : 2 * k ≤ |v| * h ^ p) (hs : 2 * ρ ≤ |c.m| * k ^ 2) (a : ℝ) :
    (∫ t in (0 : ℝ)..1, weight c ρ (a + v * t ^ p)) ≤ 2 * h := by
  have hm := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hs) (sq_nonneg _)
  obtain ⟨z, hz⟩ := ribbon_strip hp hh hk hv a
  have hv' : 2 * (|c.m| * k) ≤ |-c.m * v| * h ^ p := by
    rw [abs_mul, abs_neg]
    linarith [mul_le_mul_of_nonneg_left hv hm.le]
  obtain ⟨y, hy⟩ := ribbon_strip hp hh (mul_pos hm hk) hv' (c.c - c.m * (a - c.d))
  have hc := weight_cont c ρ
  have hi := strip_finite z h
  have hj := strip_finite y h
  have hu : (∫ t in (0 : ℝ)..1, strip z h t + strip y h t) ≤ 2 * h := by
    rw [intervalIntegral.integral_add hi hj, two_mul]
    exact add_le_add (strip_le z hh.le) (strip_le y hh.le)
  apply le_trans _ hu
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _) (hi.add hj) ?_
  intro t ht
  have h₁ : weight c ρ (a + v * t ^ p) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  rcases le_total |a + v * t ^ p| k with hx | hx
  · rw [hz t ht hx]
    exact h₁.trans (le_add_of_nonneg_right (strip_nonneg _ _ _))
  rcases le_total |c.sourceY (a + v * t ^ p)| (|c.m| * k) with hY | hY
  · rw [hy t ht (by
      rw [show c.c - c.m * (a - c.d) + -c.m * v * t ^ p = c.sourceY (a + v * t ^ p) by
        unfold Cell.sourceY
        ring]
      exact hY)]
    exact h₁.trans (le_add_of_nonneg_left (strip_nonneg _ _ _))
  rw [weight_zero hρ (by
    rw [abs_mul, mul_comm |a + v * t ^ p|]
    rw [sq, ← mul_assoc] at hs
    exact hs.trans (mul_le_mul hY hx hk.le (abs_nonneg _)))]
  exact add_nonneg (strip_nonneg _ _ _) (strip_nonneg _ _ _)

theorem average_bound {u : ℝ} (hb : |a| + b ≤ c.w + c.b) (hb₀ : 0 ≤ b)
    (hu : ∀ a' v, |a' - c.d| + |v| ≤ c.w + c.b → |v| = b →
      (∫ t in (0 : ℝ)..1, weight c ρ (a' + v * t ^ p)) ≤ u) :
    avg c ρ a b p ≤ u := by
  have hh (a' : ℝ) (ha : |a' - c.d| + b ≤ c.w + c.b) :
      (∫ t in (0 : ℝ)..1,
        (weight c ρ (a' + b * t ^ p) + weight c ρ (a' - b * t ^ p)) / 2) ≤ u := by
    have hc := weight_cont c ρ
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have h₁ := hu a' b (by rwa [abs_of_nonneg hb₀]) (abs_of_nonneg hb₀)
    have h₂ := hu a' (-b) (by rwa [abs_neg, abs_of_nonneg hb₀]) (by rw [abs_neg, abs_of_nonneg hb₀])
    simp only [neg_mul, ← sub_eq_add_neg] at h₂
    linarith
  have hc := weight_cont c ρ
  unfold avg quad
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hp := hh (c.d + a) (by simpa using hb)
  have hn := hh (c.d - a) (by simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hb)
  linarith

theorem band_upper {u : ℝ} (hw : labelWidth c h k)
    (hu : ∀ (p : ℕ) (a v : ℝ), 0 < p → 2 * k ≤ |v| * h ^ p →
      |a - c.d| + |v| ≤ c.w + c.b →
      (∫ t in (0 : ℝ)..1, weight c ρ (a + v * t ^ p)) ≤ u) :
    c.labelMass ρ ≤ u := by
  rw [← show (∫ _t in (0 : ℝ)..1, u) = u by simp]
  rcases hw with hj | ⟨hp, hb⟩
  · rw [jitter_mean]
    refine intervalIntegral.integral_mono_on zero_le_one
      (((avg_cont c ρ c.w 1).comp (continuous_const.mul (continuous_id.pow c.p))).intervalIntegrable
        _ _) intervalIntegrable_const ?_
    intro t ht
    apply average_bound _ c.thickness
    · intro a v ha hv
      exact hu 1 a v (by norm_num) (by rwa [hv, pow_one]) ha
    · rw [abs_of_nonneg (mul_nonneg c.width.le (pow_nonneg ht.1 _)), add_comm]
      exact add_le_add_right (mul_le_of_le_one_right c.width.le (pow_le_one₀ ht.1 ht.2)) _
  · rw [ribbon_mean]
    refine intervalIntegral.integral_mono_on zero_le_one
      (((avg_cont c ρ c.b c.p).comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
        intervalIntegrable_const ?_
    intro t ht
    apply average_bound _ c.width.le
    · intro a v ha hv
      exact hu c.p a v hp (by rwa [hv]) ha
    · rw [abs_of_nonneg (mul_nonneg c.thickness ht.1)]
      exact add_le_add_left (mul_le_of_le_one_right c.thickness ht.2) _

theorem label_upper (hρ : 0 < ρ) (hh : 0 < h) (hk : 0 < k) (hw : labelWidth c h k) :
    (2 * ρ ≤ (|c.c| - |c.m| * (c.w + c.b)) * k → c.labelMass ρ ≤ h) ∧
    (2 * ρ ≤ |c.m| * k ^ 2 → c.labelMass ρ ≤ 2 * h) :=
  ⟨fun hs => band_upper hw (fun _ _ _ hp hv ha => ribbon_one hρ hh hp hk hv hs ha),
    fun hs => band_upper hw (fun _ a _ hp hv _ => ribbon_two hρ hh hp hk hv hs a)⟩

end Fusion.Geometry.Source
