module

public import Fusion.Geometry.Power
public import Fusion.Transport.Saddle

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Real MeasureTheory

namespace Pulse

variable {a a' q R b w d : ℝ} {p : ℕ}

theorem layer_ratio (ha : 0 < a) (haa : a ≤ a') (hq : a' ≤ q * a) : 1 ≤ q :=
  le_of_mul_le_mul_right (by simpa using haa.trans hq) ha

theorem layer_derivatives (ha : 0 < a) (haa : a ≤ a') (hq : a' ≤ q * a) (x : ℝ) :
    (√(a' ^ 2 + x ^ 2))⁻¹ ≤ (√(a ^ 2 + x ^ 2))⁻¹ ∧
    (√(a ^ 2 + x ^ 2))⁻¹ ≤ q * (√(a' ^ 2 + x ^ 2))⁻¹ := by
  have ha' := ha.trans_le haa
  have h₁ := layer_ratio ha haa hq
  have hq₀ : 0 < q := zero_lt_one.trans_le h₁
  refine ⟨inv_anti₀ (by positivity) (sqrt_le_sqrt (by gcongr)), ?_⟩
  have he : √(a' ^ 2 + x ^ 2) ≤ q * √(a ^ 2 + x ^ 2) := by
    rw [← Real.sqrt_sq hq₀.le, ← Real.sqrt_mul (by positivity)]
    apply sqrt_le_sqrt
    have hu := pow_le_pow_left₀ ha'.le hq 2
    have hv := mul_le_mul_of_nonneg_right (one_le_pow₀ h₁ (n := 2)) (sq_nonneg x)
    nlinarith
  rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact he

theorem layer_increments (ha : 0 < a) (haa : a ≤ a') (hq : a' ≤ q * a) {x y : ℝ} (h : x ≤ y) :
    angle a' y - angle a' x ≤ angle a y - angle a x ∧
    angle a y - angle a x ≤ q * (angle a' y - angle a' x) := by
  have h₁ (z : ℝ) := (angle_derivative ha z).sub (angle_derivative (ha.trans_le haa) z)
  have h₂ (z : ℝ) := ((angle_derivative (ha.trans_le haa) z).const_mul q).sub
    (angle_derivative ha z)
  have hm := monotone_of_deriv_nonneg (fun z => (h₁ z).differentiableAt)
    (fun z => (h₁ z).deriv.symm ▸ sub_nonneg.mpr (layer_derivatives ha haa hq z).1)
  have hn := monotone_of_deriv_nonneg (fun z => (h₂ z).differentiableAt)
    (fun z => (h₂ z).deriv.symm ▸ sub_nonneg.mpr (layer_derivatives ha haa hq z).2)
  have hu := hm h
  have hv := hn h
  dsimp at hu hv
  constructor <;> linarith

theorem layer_pair (ha : 0 < a) (haa : a ≤ a') (hq : a' ≤ q * a) (hd : 0 ≤ d) (x : ℝ) :
    pair a' d x ≤ pair a d x ∧ pair a d x ≤ q * pair a' d x := by
  have h := layer_increments ha haa hq (show -(d - x) ≤ d + x by linarith)
  rw [angle_neg, angle_neg] at h
  unfold pair
  constructor <;> linarith

theorem layer_signal (ha : 0 < a) (haa : a ≤ a') (hq : a' ≤ q * a)
    (hd : 0 ≤ d) (p : ℕ) (b : ℝ) :
    signal p a' b d ≤ signal p a b d ∧ signal p a b d ≤ q * signal p a' b d := by
  have hc := ribbon_continuous p a b d
  have hc' := ribbon_continuous p a' b d
  unfold signal
  rw [← intervalIntegral.integral_const_mul]
  exact ⟨intervalIntegral.integral_mono_on zero_le_one (hc'.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) fun t _ => (layer_pair ha haa hq hd _).1,
    intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
      ((continuous_const.mul hc').intervalIntegrable _ _) fun t _ =>
      (layer_pair ha haa hq hd _).2⟩

theorem layer_thin (ha : 0 < a) (haa : a ≤ a') (hq : a' ≤ q * a)
    (hR : 0 < R) (hd : 0 ≤ d) (p : ℕ) (b : ℝ) :
    imbalance p a R b d ≤ q * imbalance p a' R b d ∧
    imbalance p a' R b d ≤ q * imbalance p a R b d := by
  have ha' := ha.trans_le haa
  have hq₀ : 0 < q := zero_lt_one.trans_le (layer_ratio ha haa hq)
  have hn := angle_pos ha hR
  have hn' := angle_pos ha' hR
  have hr := layer_increments ha haa hq hR.le
  simp only [show angle a' 0 = 0 by simp [angle], show angle a 0 = 0 by simp [angle],
    sub_zero] at hr
  have hs := layer_signal ha haa hq hd p b
  have hs' : 0 ≤ signal p a' b d := by
    have h := signal_mono p b ha' hd
    simpa [signal, pair_zero] using h
  unfold imbalance
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hn hn', div_le_div_iff₀ hn' hn]
  constructor
  · exact mul_le_mul hs.2 hr.1 hn'.le (mul_nonneg hq₀.le hs')
  · calc
      _ ≤ signal p a b d * (q * angle a' R) := mul_le_mul hs.1 hr.2 hn.le (hs'.trans hs.1)
      _ = _ := by ring

end Pulse

namespace Pulse

variable {a a' q R b w d : ℝ} {p : ℕ}

theorem layer_spread {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, 0 ≤ x → f x ≤ q * g x) (hw : 0 ≤ w) (hd : w ≤ d) :
    spread f w d ≤ q * spread g w d := by
  unfold spread
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  intro t ht
  have hp := h (d + w * t) (add_nonneg (hw.trans hd) (mul_nonneg hw ht.1))
  have hm := h (d - w * t) (sub_nonneg.mpr ((mul_le_of_le_one_right hw ht.2).trans hd))
  linarith

theorem layer_broad (ha : 0 < a) (haa : a ≤ a') (hq : a' ≤ q * a)
    (hR : 0 < R) (hw : 0 ≤ w) (hd : w ≤ d) (p : ℕ) (b : ℝ) :
    thick p a R b w d ≤ q * thick p a' R b w d ∧
    thick p a' R b w d ≤ q * thick p a R b w d :=
  ⟨layer_spread (imbalance_continuous p a R b) (imbalance_continuous p a' R b)
    (fun _ hx => (layer_thin ha haa hq hR hx p b).1) hw hd,
    layer_spread (imbalance_continuous p a' R b) (imbalance_continuous p a R b)
    (fun _ hx => (layer_thin ha haa hq hR hx p b).2) hw hd⟩

end Pulse

theorem layer_comparison : LayerTarget := by
  intro p a a' R b w d q ha haa hq hR _ hw
  have ha' := ha.trans_le haa
  have hq₀ : 0 < q := zero_lt_one.trans_le (Pulse.layer_ratio ha haa hq)
  rw [div_le_iff₀ hq₀, mul_comm _ q]
  rcases hw.eq_or_lt with he | hp
  · subst w
    rw [abs_thick_eq _ _ _ _ ha hR, abs_thick_eq _ _ _ _ ha' hR]
    exact Pulse.layer_broad ha haa hq hR le_rfl (abs_nonneg d) p b
  · rw [thick_reduction p b d ha hR hp, thick_reduction p b d ha' hR hp]
    have h := Pulse.layer_broad ha haa hq hR (le_min hw (abs_nonneg d))
      (min_le_max : min w |d| ≤ max w |d|) p b
    have hu : 0 ≤ |d| / max w |d| := by positivity
    rw [mul_left_comm q, mul_left_comm q]
    exact ⟨mul_le_mul_of_nonneg_left h.1 hu, mul_le_mul_of_nonneg_left h.2 hu⟩

end Fusion.Geometry
