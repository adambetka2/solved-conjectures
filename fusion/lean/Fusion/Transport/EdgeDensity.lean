module

public import Fusion.Transport.JitterIntegral

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open Set

variable {S : Cell} {f : ℝ → ℝ} {a b c d L x y w u t v T : ℝ}

theorem strip_support (hf : Continuous f) (hab : a ≤ b) (hcd : c ≤ d) (hl : 0 ≤ L)
    (hu : ∀ x ∈ Icc a b, f x ≤ L)
    (hs : ∀ x ∈ Icc a b, 0 < f x → x ∈ Icc c d) :
    (∫ x in a..b, f x) ≤ L*(d-c) := by
  let μ := volume.restrict (Ioc a b)
  have he : Integrable f μ :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc (a := a) (b := b))).mono_set Ioc_subset_Icc_self
  have hi : Integrable ((Icc c d).indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator measurableSet_Icc
  have hm : f ≤ᵐ[μ] fun x => L*(Icc c d).indicator (1 : ℝ → ℝ) x := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with x hx
    have hx' := Ioc_subset_Icc_self hx
    by_cases h : x ∈ Icc c d
    · simpa only [indicator_of_mem h,Pi.one_apply,mul_one] using hu x hx'
    · rw [indicator_of_notMem h,mul_zero]
      exact le_of_not_gt fun h' => h (hs x hx' h')
  rw [intervalIntegral.integral_of_le hab]
  refine (integral_mono_ae he (hi.const_mul L) hm).trans ?_
  rw [integral_const_mul,integral_indicator_one measurableSet_Icc]
  refine mul_le_mul_of_nonneg_left ?_ hl
  unfold μ
  rw [measureReal_restrict_apply measurableSet_Icc]
  exact (measureReal_mono inter_subset_left).trans
    (by rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hcd)])

theorem jitter_length (hf : Continuous f) (hw : 0 < w) (hxy : x ≤ y) (hu : ∀ z, f z ≤ 1)
    (hs : ∀ v ∈ Icc (-1:ℝ) 1, 0 < f (u+w*v) → u+w*v ∈ Icc x y) :
    jitter f w u ≤ (y-x)/w := by
  have hc : Continuous (fun v => f (u+w*v)) := hf.comp (continuous_const.add
    (continuous_const.mul continuous_id))
  have he : (x-u)/w ≤ (y-u)/w :=
    div_le_div_of_nonneg_right (sub_le_sub_right hxy u) hw.le
  refine (strip_support hc (by norm_num : (-1:ℝ) ≤ 1) he zero_le_one
    (fun _ _ => hu _) ?_).trans (le_of_eq (by ring))
  intro v hv h
  obtain ⟨hl,hr⟩ := hs v hv h
  rw [mem_Icc,div_le_iff₀ hw,le_div_iff₀ hw]
  constructor <;> linarith

def taper (S : Cell) (f : ℝ → ℝ) (x y T : ℝ) : Prop :=
  ∀ z, |z-S.d| ≤ S.w+S.b → 0 < f z → z ∈ Icc x y ∧ S.w+S.b-|z-S.d| ≤ T

theorem jitter_taper (hf : Continuous f) (hw : 0 < S.w) (hxy : x ≤ y) (hu : ∀ z, f z ≤ 1)
    (hs : taper S f x y T) (ht : t ∈ Icc 0 1) (hz : |u-S.d| ≤ S.b*t) :
    jitter f S.w u ≤ (y-x)/S.w ∧ (t < 1-T/S.b → jitter f S.w u ≤ 0) := by
  have he (v : ℝ) (hv : v ∈ Icc (-1:ℝ) 1) :
      |u+S.w*v-S.d| ≤ S.w+S.b*t := by
    rw [add_sub_right_comm]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos hw,add_comm]
    exact add_le_add (mul_le_of_le_one_right hw.le (abs_le.mpr hv)) hz
  have hh (v : ℝ) (hv : v ∈ Icc (-1:ℝ) 1) (hp : 0 < f (u+S.w*v)) :=
    hs _ ((he v hv).trans (add_le_add_right (mul_le_of_le_one_right S.width.le ht.2) S.w)) hp
  refine ⟨jitter_length hf hw hxy hu (fun v hv hp => (hh v hv hp).1),?_⟩
  intro hl
  have hc : Continuous (fun v => f (u+S.w*v)) := hf.comp (continuous_const.add
    (continuous_const.mul continuous_id))
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1:ℝ) ≤ 1)
    (hc.intervalIntegrable _ _) (intervalIntegrable_const (c := (0:ℝ))) (fun v hv => by
      apply le_of_not_gt
      intro hp
      have hb := (div_lt_iff₀ S.width).mp (show T/S.b < 1-t by linarith)
      linarith only [hb,he v hv,(hh v hv hp).2])
  simpa only [jitter,intervalIntegral.integral_zero] using hi

theorem tapered_mass (hf : Continuous f) (hp : 0 < S.p) (hw : 0 < S.w) (hxy : x ≤ y)
    (hT : 0 ≤ T) (hu : ∀ z, f z ≤ 1) (hs : taper S f x y T) :
    S.incident f ≤ T*(y-x)/(2*S.b*S.w) := by
  have hb := S.width
  have he (t : ℝ) (ht : t ∈ Icc 0 1) :
      arms S f t ≤ (y-x)/(2*S.w) ∧ (0 < arms S f t → t ∈ Icc (1-T/S.b) 1) := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_of_le_one ht.1 ht.2 hp.ne') hb.le
    have ha := mul_nonneg hb.le (pow_nonneg ht.1 S.p)
    have h₁ := jitter_taper hf hw hxy hu hs ht (u := S.d+S.b*t^S.p)
      (by rw [add_sub_cancel_left,abs_of_nonneg ha]; exact hh)
    have h₂ := jitter_taper hf hw hxy hu hs ht (u := S.d-S.b*t^S.p)
      (by rw [sub_sub_cancel_left,abs_neg,abs_of_nonneg ha]; exact hh)
    unfold arms
    constructor
    · rw [show (y-x)/(2*S.w) = ((y-x)/S.w+(y-x)/S.w)/4 by field_simp; ring]
      exact div_le_div_of_nonneg_right (add_le_add h₁.1 h₂.1) (by norm_num)
    · intro hz
      refine ⟨le_of_not_gt (fun hl => ?_),ht.2⟩
      linarith only [hz,h₁.2 hl,h₂.2 hl]
  rw [incident_arms S hf]
  refine (strip_support (arms_continuous S hf) zero_le_one
    (sub_le_self 1 (div_nonneg hT hb.le)) (div_nonneg (sub_nonneg.mpr hxy)
      (by positivity : 0 ≤ 2*S.w)) (fun t ht => (he t ht).1) (fun t ht => (he t ht).2)).trans ?_
  exact le_of_eq (by ring)

end Island

end Fusion.Transport
