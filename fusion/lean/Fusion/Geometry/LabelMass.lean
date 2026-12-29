module

public import Fusion.Geometry.LabelBands

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set MeasureTheory

namespace Source

variable {c : Cell} {ρ h u v a b r x : ℝ} {p : ℕ}

theorem core_weight (hρ : 0 < ρ) (hr : 0 ≤ r) (hx : |x - c.d| ≤ r)
    (hu : (|c.d| + r) * (|c.c| + |c.m| * r) ≤ ρ) : weight c ρ x = 1 := by
  apply weight_one hρ
  rw [abs_mul]
  have h₁ : |x| ≤ |c.d| + r := by
    linarith [abs_sub_abs_le_abs_sub x c.d]
  have h₂ : |c.sourceY x| ≤ |c.c| + |c.m| * r := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) _
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) (add_nonneg (abs_nonneg _) hr)).trans hu

theorem full_quad (hρ : 0 < ρ) (hh : |a| + |b| ≤ r)
    (hu : (|c.d| + r) * (|c.c| + |c.m| * r) ≤ ρ) : quad c ρ a b = 1 := by
  have hr := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hh
  have he (x : ℝ) (hx : |x - c.d| ≤ r) := core_weight hρ hr hx hu
  have ha := abs_le.mp (le_refl |a|)
  have hb := abs_le.mp (le_refl |b|)
  unfold quad
  rw [he _ (abs_le.mpr ⟨by linarith, by linarith⟩),
    he _ (abs_le.mpr ⟨by linarith, by linarith⟩),
    he _ (abs_le.mpr ⟨by linarith, by linarith⟩),
    he _ (abs_le.mpr ⟨by linarith, by linarith⟩)]
  norm_num

theorem inner_lower (ha : 0 ≤ v) (hh : 0 ≤ h) (he : v + h ≤ 1)
    (hu : ∀ t ∈ Icc v (v + h), u ≤ quad c ρ a (b * t ^ p)) : h * u ≤ avg c ρ a b p := by
  have hc := quad_cont c ρ (continuous_const (y := a)) (continuous_const.mul (continuous_id.pow p))
    (g := fun t : ℝ => b * t ^ p)
  have heq : h * u = ∫ _t in v..(v + h), u := by simp
  rw [heq]
  exact (intervalIntegral.integral_mono_on (le_add_of_nonneg_right hh) intervalIntegrable_const
    (hc.intervalIntegrable _ _) hu).trans
    (intervalIntegral.integral_mono_interval ha (le_add_of_nonneg_right hh) he
      (Filter.Eventually.of_forall (fun _ => quad_nonneg _ _ _ _)) (hc.intervalIntegrable _ _))

theorem ribbon_lower (hρ : 0 < ρ) (hh : h ∈ Ioc 0 1)
    (hu : (|c.d| + c.b * h ^ c.p + c.w) *
      (|c.c| + |c.m| * (c.b * h ^ c.p + c.w)) ≤ ρ) : h ≤ c.labelMass ρ := by
  rw [ribbon_mean, ← show (∫ _t in (0 : ℝ)..1, h) = h by simp]
  refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
    (((avg_cont c ρ c.b c.p).comp (continuous_const.mul continuous_id)).intervalIntegrable _ _) ?_
  intro s hs
  rw [← mul_one h]
  refine inner_lower (v := 0) le_rfl hh.1.le (by simpa using hh.2) ?_
  intro t ht
  apply le_of_eq
  symm
  apply full_quad hρ _ (by rwa [← add_assoc])
  rw [abs_of_nonneg (mul_nonneg c.thickness hs.1),
    abs_of_nonneg (mul_nonneg c.width.le (pow_nonneg ht.1 _)), add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 (by simpa using ht.2) _)
    c.width.le) (mul_le_of_le_one_right c.thickness hs.2)

theorem jitter_lower (hρ : 0 < ρ) (hh : h ∈ Ioc 0 1) (hd : c.d = 0)
    (hw : c.b + c.w * h ≤ c.w) (hu : c.w * h * (|c.c| + |c.m| * (c.w * h)) ≤ ρ) :
    h / 2 ≤ c.labelMass ρ := by
  have hw₀ : 0 < c.w := by linarith [c.width, mul_nonneg c.thickness hh.1.le]
  have hh₀ := mul_nonneg hw₀.le hh.1.le
  have hu' : (|c.d| + c.w * h) * (|c.c| + |c.m| * (c.w * h)) ≤ ρ := by simpa [hd] using hu
  rw [jitter_mean, ← show (∫ _t in (0 : ℝ)..1, h / 2) = h / 2 by simp]
  refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
    (((avg_cont c ρ c.w 1).comp (continuous_const.mul (continuous_id.pow c.p))).intervalIntegrable
      _ _) ?_
  intro t ht
  let a := c.b * t ^ c.p
  have ha : 0 ≤ a := mul_nonneg c.width.le (pow_nonneg ht.1 _)
  have hb : a ≤ c.b := mul_le_of_le_one_right c.width.le (pow_le_one₀ ht.1 ht.2)
  have he : a / c.w + h ≤ 1 := by
    rw [← le_sub_iff_add_le, div_le_iff₀ hw₀]
    linarith
  rw [show h / 2 = h * (1 / 2) by ring]
  refine inner_lower (div_nonneg ha hw₀.le) hh.1.le he ?_
  intro s hs
  have hs₀ := (div_le_iff₀ hw₀).mp hs.1
  have hs₁ := (le_div_iff₀ hw₀).mp (sub_le_iff_le_add.mpr hs.2)
  change 1 / 2 ≤ quad c ρ a (c.w * s ^ 1)
  unfold quad
  rw [pow_one, core_weight (x := c.d + a - c.w * s) hρ hh₀
    (abs_le.mpr ⟨by linarith, by linarith⟩) hu',
    core_weight (x := c.d - a + c.w * s) hρ hh₀ (abs_le.mpr ⟨by linarith, by linarith⟩) hu']
  linarith [weight_nonneg c ρ (c.d + a + c.w * s), weight_nonneg c ρ (c.d - a - c.w * s)]

end Source

theorem label_mass : LabelTarget := by
  intro c ρ h hρ hh
  exact ⟨fun _ hk hw => Source.label_upper hρ hh.1 hk hw,
    Source.ribbon_lower hρ hh, Source.jitter_lower hρ hh⟩

end Fusion.Geometry
