module

public import Fusion.Geometry.ReceiverPeak

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Strip

open Set Real Transport Island

open CellTest MeasureTheory

variable {B : FlightBox} {c : Cell} {F : Flux c} {v : Flow c}
    {m₀ k θ β ω t t₀ r u x z s h d C L U ε : ℝ}

def contraction (C : ℝ) := C/max 1 C

theorem contraction_range (hc : 0 < C) :
    0 < contraction C ∧ contraction C ≤ 1 ∧ contraction C*max 1 C = C := by
  have hp := zero_lt_one.trans_le (le_max_left (1:ℝ) C)
  exact ⟨div_pos hc hp,(div_le_one hp).mpr (le_max_right _ _),div_mul_cancel₀ _ hp.ne'⟩

theorem scale_peak (a : launch B m₀ c k θ) (hc : 0 < C) (hs : 0 < s) :
    C*contraction C*peakScale c k s ≤ peakScale c k (C*s) := by
  obtain ⟨hq,hu,he⟩ := contraction_range hc
  have hp := a.spread_pos
  have hh : contraction C*(C*s+spread c k) ≤ C*(s+spread c k) := by
    have hl := mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) C) hq.le
    have hi : contraction C ≤ C := by linarith
    linarith only [mul_le_mul_of_nonneg_right hi hp.le,mul_le_of_le_one_left
      (mul_pos hc hs).le hu]
  unfold peakScale
  rw [← mul_div_assoc (C*contraction C),div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hc.le (sq_nonneg s))]

theorem scale_root (hc : 0 < C) (s : ℝ) : √(C*s) ≤ max 1 C*√s := by
  rw [Real.sqrt_mul hc.le]
  have hu : √C ≤ max 1 C := by
    rw [Real.sqrt_le_iff]
    have h₁ := le_max_left (1:ℝ) C
    have h₂ := le_max_right (1:ℝ) C
    exact ⟨by linarith,by nlinarith⟩
  exact mul_le_mul_of_nonneg_right hu (sqrt_nonneg _)

theorem scale_local (a : launch B m₀ c k θ) (hc : 0 < C) (hs : 0 < s) (z : ℝ) :
    C*contraction C*localScale c k z s ≤ localScale c k z (C*s) := by
  let D := |deriv (sampleLabel c k) z|
  have hn : 0 ≤ D := abs_nonneg _
  have hw := a.width
  obtain ⟨hq,hu,he⟩ := contraction_range hc
  have hh : D+√(C*s) ≤ max 1 C*(D+√s) := by
    linarith only [scale_root hc s,mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) C) hn]
  have hi : contraction C*(s/(c.w*(D+√s))) ≤ C*s/(c.w*(D+√(C*s))) := by
    rw [← mul_div_assoc (contraction C),div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ contraction C*s*c.w),
      congrArg (fun y => y*s*c.w*(D+√s)) he]
  have hv : contraction C*min 1 (s/(c.w*(D+√s))) ≤ min 1 (C*s/(c.w*(D+√(C*s)))) :=
    le_min ((mul_le_of_le_one_right hq.le (min_le_left _ _)).trans hu)
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hq.le).trans hi)
  unfold localScale
  unfold D at hv
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left hv (mul_pos hc hs).le)

theorem scale_upper (hC : 1 ≤ C) (hs : 0 < s) (hu : 0 ≤ u) :
    (C*s)^2/(C*s+u) ≤ C^2*(s^2/(s+u)) := by
  rw [mul_pow,mul_div_assoc]
  have hp := zero_lt_one.trans_le hC
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (add_le_add (le_mul_of_one_le_left hs.le hC) le_rfl)) (sq_nonneg _)

theorem scale_fold (hC : 1 ≤ C) (hs : 0 < s) (hw : 0 < c.w) :
    foldScale c (C*s) ≤ C^2*foldScale c s := by
  have hp := zero_lt_one.trans_le hC
  have he := scale_root hp s
  rw [max_eq_right hC] at he
  have hh : min 1 (√(C*s)/c.w) ≤ C*min 1 (√s/c.w) := by
    rw [mul_min_of_nonneg _ _ hp.le,mul_one,← mul_div_assoc C]
    exact le_min ((min_le_left _ _).trans hC)
      ((min_le_right _ _).trans (div_le_div_of_nonneg_right he hw.le))
  exact (mul_le_mul_of_nonneg_left hh (mul_pos hp hs).le).trans_eq (by unfold foldScale; ring)

theorem launch.broad (a : launch B m₀ c k θ) (hm : 0 < m₀) (t : ℝ) (hd : 0 < d) :
    d*envelope c k t d ≤ 64*(1/m₀)*foldScale c d := by
  have hw := a.width
  have h₁ : 1 ≤ 1/m₀ := (one_le_div hm).mpr (a.2.1.trans a.2.2.1)
  have h₂ : 1 ≤ c.m*(1/m₀)^2 := by
    have hh := a.2.1
    field_simp
    nlinarith [a.2.2.1]
  have hh : coversWidth c (√d) (√d/c.w) := Or.inl (le_of_eq (by field_simp))
  have hr := Island.fold_envelope a.curve (hm.trans_le a.2.1) a.2.2.1 h₁ h₂ t hd
    (by positivity) hh
  have he : envelope c k t d ≤ 64*(1/m₀)*min 1 (√d/c.w) := by
    rw [mul_min_of_nonneg _ _ (by positivity),mul_one]
    exact le_min ((envelope_range _ _ _ _).2.trans (by linarith)) hr
  exact (mul_le_mul_of_nonneg_left he hd.le).trans_eq (by unfold foldScale; ring)

theorem launch.regular_bound (a : launch B m₀ c k θ) (hu : 0 < u)
    (hx : ∀ x, |x-c.d| ≤ c.w+c.b → u ≤ |deriv (sampleLabel c k) x|)
    (t : ℝ) (hd : 0 < d) :
    d*envelope c k t d ≤ 129*(d^2/(d+u*c.w)) := by
  have hw := a.width
  have h₁ := Island.transverse_envelope a.curve hw hu hx t hd
  rw [← mul_div_assoc (2:ℝ),le_div_iff₀ (by positivity)] at h₁
  rw [← mul_div_assoc (129:ℝ),le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h₁ hd.le,
    mul_le_mul_of_nonneg_right (envelope_range c k t d).2 (sq_nonneg d)]

end Fusion.Geometry.Strip
