module

public import Fusion.Transport.JitterSlab

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open Geometry

variable {S : Cell} {z r h s : ℝ} {f : ℝ → ℝ}

theorem displaced_slab (S : Cell) (z r : ℝ) :
    S.incident (slab S r z) = (Source.shifted S z).labelMass (r*S.Q) := by
  rw [Cell.labelMass,Source.shift_average]
  simp only [Source.shifted,Cell.sourceY,zero_mul,sub_zero]
  rfl

theorem slab_floor (hr : 0 < r) (hh : 0 < h) (hm : h ≤ 1) (hw : focusedWidth S z r h) :
    h/4 ≤ S.incident (slab S (r/4) z) := by
  rw [displaced_slab]
  have hρ := mul_pos (show 0 < r/4 by positivity) S.depth
  rcases hw with ⟨hl,hu⟩ | ⟨hl,hp,rfl,hu⟩
  · have hw' : 0 < S.w := by linarith [S.width,abs_nonneg (z-S.d)]
    apply jitter_average (show 0 < (Source.shifted S z).w from hw') hh hm
      (by change 2*(S.b+|S.d-z|) ≤ S.w; rw [abs_sub_comm]; exact hl)
    intro x hx
    apply Source.weight_one hρ
    simp only [Source.shifted,Cell.sourceY,zero_mul,sub_zero,abs_mul,abs_of_pos S.depth]
    change |x| ≤ S.w*h/4 at hx
    rw [hu] at hx
    exact mul_le_mul_of_nonneg_right hx S.depth.le
  · refine Source.ribbon_lower hρ ⟨by positivity,by linarith⟩ ?_
    have he : (1/4:ℝ)^S.p ≤ 1/4 :=
      pow_le_of_le_one (by norm_num) (by norm_num) hp.ne'
    have hu' : S.b*(h/4)^S.p ≤ r/4 := by
      rw [show h/4 = h*(1/4) by ring,mul_pow,← mul_assoc,hu]
      linarith only [mul_le_mul_of_nonneg_left he hr.le]
    simpa only [Source.shifted,sub_self,hl,abs_zero,abs_of_pos S.depth,zero_mul,zero_add,add_zero]
      using mul_le_mul_of_nonneg_right hu' S.depth.le

theorem slab_compare (hs : 0 < s) (hr : 0 < r) (hf : Continuous f)
    (hn : ∀ x, |x-S.d| ≤ S.w+S.b → 0 ≤ f x)
    (hu : ∀ x, |x-S.d| ≤ S.w+S.b → |x-z| ≤ r/2 → s ≤ f x) :
    s*S.incident (slab S (r/4) z) ≤ S.incident f := by
  rw [← Cell.incident_scale]
  refine S.incident_compare (continuous_const.mul (slab_continuous S _ z)) hf ?_
  intro x hx
  by_cases hv : |x-z| ≤ r/2
  · exact (mul_le_of_le_one_right hs.le (lowLabel_range _ _).2).trans (hu x hx hv)
  · have ht : 2*(r/4*S.Q) ≤ |(x-z)*S.Q| := by
      rw [abs_mul,abs_of_pos S.depth]
      linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge hv) S.depth.le]
    rw [slab,lowLabel_zero (mul_pos (by positivity) S.depth) ht,mul_zero]
    exact hn x hx

end Island

end Fusion.Transport
