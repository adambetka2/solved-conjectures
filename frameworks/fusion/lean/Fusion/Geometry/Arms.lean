module

public import Fusion.Geometry.Guard

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set Real

namespace Source

variable {c : Cell} {t z u r d e v : ℝ} {f : ℝ → ℝ}

theorem arm_fan (hf : Continuous f) (hr : ∀ x, f x ∈ Icc 0 1)
    (hz : z ∈ Ioo 0 1) (hv : ∀ x y, v ≤ x → y ≤ -v → (f x + f y) / 2 ≤ e)
    (hu : |u| ≤ d + c.w) (hd : v + c.w + d ≤ c.b * z ^ c.p) :
    Cell.fan c.p c.b f u ∈ Icc 0 (z + (1 - z) * e) := by
  let F := Cell.litPair c.p c.b f u
  have hc : Continuous F := by unfold F Cell.litPair; fun_prop
  have hp (t : ℝ) : F t ∈ Icc 0 1 := by
    unfold F Cell.litPair
    have ha := hr (u + c.b * t ^ c.p)
    have hb := hr (u - c.b * t ^ c.p)
    exact ⟨by linarith [ha.1,hb.1], by linarith [ha.2,hb.2]⟩
  have h₀ : (∫ t in (0 : ℝ)..z, F t) ≤ z := by
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hz.1.le (hc.intervalIntegrable _ _)
      intervalIntegrable_const (fun t _ => (hp t).2)
    simpa using h
  have h₁ : (∫ t in z..1, F t) ≤ (1 - z) * e := by
    have h (t : ℝ) (ht : t ∈ Icc z 1) : F t ≤ e := by
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1.le ht.1 c.p) c.width.le
      exact hv _ _ (by linarith [(abs_le.mp hu).1]) (by linarith [(abs_le.mp hu).2])
    simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hz.2.le (hc.intervalIntegrable _ _)
      intervalIntegrable_const h
  refine ⟨intervalIntegral.integral_nonneg zero_le_one fun t _ => (hp t).1, ?_⟩
  have he := add_le_add h₀ h₁
  rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)] at he
  exact he

theorem arm_mean (hf : Continuous f) (hr : ∀ x, f x ∈ Icc 0 1)
    (hz : z ∈ Ioo 0 1) (hv : ∀ x y, v ≤ x → y ≤ -v → (f x + f y) / 2 ≤ e)
    (hu : |c.d| ≤ d) (hd : v + c.w + d ≤ c.b * z ^ c.p) :
    c.incident f ≤ z + (1 - z) * e := by
  let G := Cell.litPair 1 c.w (Cell.fan c.p c.b f) c.d
  have hh (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) : ‖G t‖ ≤ z + (1 - z) * e := by
    rw [uIoc_of_le zero_le_one] at ht
    have h₀ := mul_nonneg c.thickness ht.1.le
    have h₁ := mul_le_of_le_one_right c.thickness ht.2
    have hp (u : ℝ) (h : |u| ≤ d + c.w) := arm_fan hf hr hz hv h hd
    have ha := hp (c.d + c.w * t) (by rw [abs_le]; constructor <;> linarith [abs_le.mp hu])
    have hb := hp (c.d - c.w * t) (by rw [abs_le]; constructor <;> linarith [abs_le.mp hu])
    rw [Real.norm_eq_abs]
    unfold G Cell.litPair
    rw [pow_one, abs_of_nonneg (by linarith [ha.1,hb.1])]
    linarith [ha.2,hb.2]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hh
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hi
  rw [c.incident_fan]
  exact (le_abs_self _).trans hi

def screen (a x : ℝ) : ℝ := max 0 (min 1 (1 + x / a))

theorem screen_range (a x : ℝ) : screen a x ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem screen_pass {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : screen a x = 1 := by
  rw [screen, min_eq_left (le_add_of_nonneg_right (div_nonneg hx ha.le)), max_eq_right zero_le_one]

theorem screen_stop {a x : ℝ} (ha : 0 < a) (hx : x ≤ -a) : screen a x = 0 := by
  have hu : x / a ≤ -1 := (div_le_iff₀ ha).mpr (by linarith)
  rw [screen, max_eq_left (min_le_of_right_le (by linarith))]

end Source

end Fusion.Geometry
