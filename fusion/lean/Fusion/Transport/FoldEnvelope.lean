module

public import Fusion.Transport.CoreSlice
public import Fusion.Transport.SourceCurve

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open Geometry

variable {S : Cell} {t d k q h r : ℝ}

theorem scaled_width {c : ℝ} (hc : 1 ≤ c) (hh : 0 < h) (hw : coversWidth S r h) :
    coversWidth S (c*r) (c*h) := by
  have hp := zero_le_one.trans hc
  rcases hw with he | ⟨hl,he⟩
  · exact Or.inl (by linarith only [mul_le_mul_of_nonneg_left he hp])
  · have hu : c ≤ c^S.p := by simpa using pow_le_pow_right₀ hc (show 1 ≤ S.p from hl)
    have ht := mul_le_mul_of_nonneg_right hu (mul_nonneg S.width.le (pow_nonneg hh.le S.p))
    exact Or.inr ⟨hl,by rw [mul_pow]; linarith only [ht,mul_le_mul_of_nonneg_left he hp]⟩

theorem fold_core (hk : 0 < k) (hm : 0 < S.m) (hu : S.m ≤ 1) (hq : 1 ≤ q)
    (hc : 1 ≤ S.m*q^2) (t : ℝ) (hd : 0 < d) (hh : 0 < h) (hw : coversWidth S (√d) h) :
    coreMass S k t d ≤ 32*q*h := by
  have hq' := zero_lt_one.trans_le hq
  have he : labelWidth S (16*q*h) (2*(4*q*√d)) := by
    unfold labelWidth
    rw [show 2*(2*(4*q*√d)) = 16*q*√d by ring]
    exact scaled_width (by linarith : 1 ≤ 16*q) hh hw
  rw [show 32*q*h = 2*(16*q*h) by ring]
  refine core_double (P := fun x => 0 ≤ deriv (sampleLabel S k) x) hd
    (by positivity) (by positivity) he ?_
  intro x y hxy hx hy hxy'
  have hl : S.m*(y-x)^2 ≤ 16*d := by
    by_cases h : 0 ≤ deriv (sampleLabel S k) x
    · have hp := mul_nonpos_of_nonneg_of_nonpos (hxy'.mp h) (sub_nonpos.mpr hxy.le)
      linarith only [hp,(label_quadratic hk hm hu y x).2,
        (abs_le.mp (core_span hx hy)).1]
    · have hp := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (sub_nonneg.mpr hxy.le)
      linarith only [hp,(label_quadratic hk hm hu x y).2,
        (abs_le.mp (core_span hy hx)).1]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (4*q),sq_sqrt hd.le]
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg q),
    mul_le_mul_of_nonneg_right hc (sq_nonneg (y-x))]

theorem fold_envelope (hk : 0 < k) (hm : 0 < S.m) (hu : S.m ≤ 1) (hq : 1 ≤ q)
    (hc : 1 ≤ S.m*q^2) (t : ℝ) (hd : 0 < d) (hh : 0 < h) (hw : coversWidth S (√d) h) :
    envelope S k t d ≤ 64*q*h := by
  have hq' := zero_lt_one.trans_le hq
  rw [show 64*q*h = 2*(32*q*h) by ring]
  refine envelope_bound S k t (P := fun a b => ∃ j, 0 < j ∧ coversWidth S (√a) j ∧ b = 32*q*j)
    ?_ hd ⟨h,hh,hw,rfl⟩
  rintro a _ ha ⟨j,hj,hj',rfl⟩
  refine ⟨by positivity,fold_core hk hm hu hq hc t ha hj hj',32*q*(2*j),
    by linarith only [mul_pos hq' hj],2*j,by positivity,?_,rfl⟩
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
  exact scaled_width (by norm_num : (1:ℝ) ≤ 2) hj hj'

end Island

end Fusion.Transport
