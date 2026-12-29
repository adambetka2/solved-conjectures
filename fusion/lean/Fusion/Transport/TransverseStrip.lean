module

public import Fusion.Transport.ClosedStrip
public import Fusion.Transport.CoreSlice
public import Fusion.Transport.SourceSlope

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry

namespace Island

variable {S : Cell} {t d k v : ℝ}

theorem transverse_core (hk : 0 < k) (hw : 0 < S.w) (hv : 0 < v)
    (hu : ∀ x, |x-S.d| ≤ S.w+S.b → v ≤ |deriv (sampleLabel S k) x|) (t : ℝ) (hd : 0 < d) :
    coreMass S k t d ≤ 64*d/(v*S.w) := by
  have he : labelWidth S (64*d/(v*S.w)) (2*(16*d/v)) := by
    left; exact le_of_eq (by field_simp; ring)
  refine core_single hd (by positivity) (by positivity) he ?_
  intro x y hxy hx hy
  have hf : Differentiable ℝ (sampleLabel S k) := fun z => (sample_first S hk z).differentiableAt
  obtain ⟨z,hz,h⟩ := exists_deriv_eq_slope (sampleLabel S k) hxy
    (label_continuous S k).continuousOn hf.differentiableOn
  have hm := hu z (abs_le.mpr ⟨by linarith [(abs_le.mp hx.1).1,hz.1],
    by linarith [(abs_le.mp hy.1).2,hz.2]⟩)
  rw [h,abs_div,abs_of_pos (sub_pos.mpr hxy),le_div_iff₀ (sub_pos.mpr hxy)] at hm
  rw [le_div_iff₀ hv,mul_comm]
  exact hm.trans (core_span hy hx)

theorem transverse_envelope (hk : 0 < k) (hw : 0 < S.w) (hv : 0 < v)
    (hu : ∀ x, |x-S.d| ≤ S.w+S.b → v ≤ |deriv (sampleLabel S k) x|) (t : ℝ) (hd : 0 < d) :
    envelope S k t d ≤ 2*(64*d/(v*S.w)) := by
  refine envelope_bound S k t (P := fun a b => b = 64*a/(v*S.w)) ?_ hd rfl
  rintro a _ ha rfl
  exact ⟨by positivity,transverse_core hk hw hv hu t ha,
    64*(4*a)/(v*S.w),le_of_eq (by ring),rfl⟩

end Island

theorem transverse_strip : TransverseTarget := by
  intro R Q Θ hr hq hn
  refine ⟨blur R Q Θ,blur_pos hr hq hn,?_⟩
  rintro S F k θ rfl rfl ha ht hs σ hb H hp hH hc hw v hv hu y
  refine (F.closed_focus ha ht hs hb hp hH hc y).trans ?_
  refine (mul_le_mul_of_nonneg_left (transverse_envelope ha.1 hw hv hu _ (mul_pos hr hp))
    (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  exact le_of_eq (by ring)

end Fusion.Transport
