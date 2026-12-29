module

public import Fusion.Geometry.HotAddress

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Strip

open Set Real Transport Island

open CellTest MeasureTheory

variable {B : FlightBox} {c : Cell} {m₀ k θ t t₀ r x z h u τ : ℝ}

theorem launch.far_label (a : launch B m₀ c k θ) (hm : 0 < m₀)
    (hx : sampleLabel c k x ≤ cut c t+m₀*c.w^2/4096)
    (hs : |deriv (sampleLabel c k) x| ≤ m₀*c.w/128)
    {y : ℝ} (hy : c.w/32 ≤ |y-x|) :
    sampleLabel c k y ≤ cut c t-m₀*c.w^2/4096 := by
  have ha := label_quadratic a.curve (hm.trans_le a.2.1) a.2.2.1 x y
  have h₁ : deriv (sampleLabel c k) x*(y-x) ≤ m₀*(y-x)^2/4 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have hb : |deriv (sampleLabel c k) x| ≤ m₀*|y-x|/4 :=
      hs.trans (by linarith only [mul_le_mul_of_nonneg_left hy hm.le])
    linarith only [mul_le_mul_of_nonneg_right hb (abs_nonneg (y-x)),congrArg (m₀ * ·)
      (sq_abs (y-x))]
  have h₂ : c.w^2/1024 ≤ (y-x)^2 := by
    have hh := pow_le_pow_left₀ (by linarith [a.width]) hy 2
    rw [sq_abs] at hh
    linarith
  linarith only [ha.2,hx,h₁,mul_nonneg hm.le (sq_nonneg (y-x)),mul_le_mul_of_nonneg_left h₂ hm.le,
    mul_le_mul_of_nonneg_right a.2.1 (sq_nonneg (y-x))]

theorem launch.left_gain (a : launch B m₀ c k θ) (hh : 0 < h) (z : ℝ)
    (hz : ∀ y, c.w/32 ≤ |y-z| → sampleLabel c k y ≤ cut c (t-h)) :
    0 < ambient c k (t-h)-ambient c k t := by
  let f := slab c (c.w/32) z
  have hw := a.width
  have hp : 0 < c.w/32 := by positivity
  have hc : Continuous f := slab_continuous _ _ _
  have hf : c.incident f ≤ 1/8 := slab_mass z hp (by norm_num) (Or.inl (by linarith))
  have hi : c.incident (fun y => h/2-h*f y) ≤ ambient c k (t-h)-ambient c k t := by
    rw [inlet_value,inlet_value,← c.incident_sub (inlet_cont _ _ _) (inlet_cont _ _ _)]
    refine c.incident_compare (continuous_const.sub (continuous_const.mul hc))
      ((inlet_cont _ _ _).sub (inlet_cont _ _ _)) fun y hy => ?_
    have he := (a.grade hy).1
    have hq : h/2 ≤ h*address c k y := by nlinarith
    rcases le_total |y-z| (c.w/32) with h'|h'
    · have h₁ : min t (address c k y)-h ≤ min (t-h) (address c k y) :=
        le_min (sub_le_sub (min_le_left _ _) le_rfl)
          ((sub_le_self _ hh.le).trans (min_le_right _ _))
      rw [show f y = 1 from slab_one _ hp (Or.inl h')]
      unfold green
      linarith only [h₁,hq]
    have h₁ : address c k y ≤ t-h := by
      have hh' := hz y h'
      rw [← cut_address c k y] at hh'
      have h₃ := cut_diff c (address c k y) (t-h)
      exact (mul_le_mul_iff_right₀ (mul_pos (by norm_num : (0:ℝ) < 2) (area_pos c))).mp
        (by linarith only [h₃,hh'])
    have hn : 0 ≤ f y := (lowLabel_range _ _).1
    unfold green
    rw [min_eq_right h₁,min_eq_right (h₁.trans (sub_le_self t hh.le))]
    linarith only [hq,mul_nonneg hh.le hn]
  rw [c.incident_sub continuous_const (show Continuous (fun y => h*f y) from continuous_const.mul hc),c.incident_const,
    c.incident_scale] at hi
  linarith only [hi,hh,mul_le_mul_of_nonneg_left hf hh.le]

theorem launch.avoidance (a : launch B m₀ c k θ) (hm : 0 < m₀)
    (ht : hottest (ambient c k) t) (x : ℝ) :
    m₀/4096*c.w^2 ≤ |sampleLabel c k x-cut c t|+c.w*|deriv (sampleLabel c k) x| := by
  by_contra! h
  have hw := a.width
  have hp := area_pos c
  have hx : sampleLabel c k x ≤ cut c t+m₀*c.w^2/4096 := by
    linarith only [h,le_abs_self (sampleLabel c k x-cut c t),mul_nonneg hw.le
      (abs_nonneg (deriv (sampleLabel c k) x))]
  have hs : |deriv (sampleLabel c k) x| ≤ m₀*c.w/128 := by
    apply (mul_le_mul_iff_right₀ hw).mp
    linarith only [h,abs_nonneg (sampleLabel c k x-cut c t),mul_pos hm (sq_pos_of_pos hw)]
  let d := m₀*c.w^2/4096/(2*(c.R*c.Q))
  have hd : 0 < d := by unfold d; positivity
  have he : cut c (t-d) = cut c t-m₀*c.w^2/4096 := by
    have hu : d*(2*(c.R*c.Q)) = m₀*c.w^2/4096 := div_mul_cancel₀ _ (by positivity)
    unfold cut
    linarith only [hu]
  exact (not_lt.mpr (sub_nonpos.mpr (a.all_max ht (t-d))))
    (a.left_gain hd x fun y hy => he.symm ▸ a.far_label hm hx hs hy)

end Fusion.Geometry.Strip
