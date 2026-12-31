module

public import Fusion.Geometry.PeakEnvelope
public import Fusion.Transport.SlabFloor

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Strip

open Set Real Transport Island

open CellTest MeasureTheory

variable {B : FlightBox} {c : Cell} {m₀ k θ t t₀ r x z h u τ : ℝ}

def rangeRadius (c : Cell) (τ : ℝ) := c.w+c.b*(1-τ)^c.p

theorem range_width (c : Cell) (hl : 0 ≤ τ) (hu : τ ≤ 1) :
    c.w ≤ rangeRadius c τ ∧ rangeRadius c τ ≤ c.w+c.b := by
  have hp := sub_nonneg.mpr hu
  exact ⟨le_add_of_nonneg_right (mul_nonneg c.width.le (pow_nonneg hp _)),
    add_le_add le_rfl (mul_le_of_le_one_right c.width.le (pow_le_one₀ hp (by linarith)))⟩

theorem core_width (hz : core c z) : |z-c.d| ≤ c.w+c.b := by
  have hh : |z-c.d| ≤ rangeRadius c (1/2) := by
    simpa only [core,rangeRadius,show (1:ℝ)-1/2 = 1/2 by norm_num] using hz
  exact hh.trans (range_width c (by norm_num) (by norm_num)).2

theorem local_nonneg (c : Cell) (k z : ℝ) (hr : 0 < r) : 0 ≤ localScale c k z r := by
  have := c.thickness
  unfold localScale
  positivity

theorem label_mass (c : Cell) (k t r : ℝ) : 0 ≤ bandMass c k t r :=
  c.incident_nonneg (f := fun x => lowLabel (r/4) (sampleLabel c k x-cut c t))
    fun _ => (lowLabel_range _ _).1

theorem launch.window_gain (a : launch B m₀ c k θ) (hm : 0 < m₀)
    (hl : 0 < τ) (hu : τ ≤ 1) (hz : |z-c.d| ≤ rangeRadius c τ)
    (hr : 0 < r) (ht : |sampleLabel c k z-cut c t| ≤ r/8)
    (hh : 0 < h) (hw : h ≤ c.w) (hs : h*(|deriv (sampleLabel c k) z|+h) ≤ r/8) :
    τ*(h/c.w)/16 ≤ bandMass c k t r := by
  have hb : ∀ u ∈ Icc (1-τ) 1, |z-c.d| ≤ c.w+c.b*u^c.p := by
    intro u ht
    exact hz.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hu) ht.1 _) c.width.le))
  have hs₀ := tail_floor a.2.2.2 hh hw hl hu hb
  let f (x : ℝ) := lowLabel (r/4) (sampleLabel c k x-cut c t)
  have hc : Continuous f := (lowLabel_cont _).comp ((label_continuous _ _).sub continuous_const)
  have hi : 1*c.incident (slab c (h/4) z) ≤ c.incident f := by
    apply slab_compare zero_lt_one hh hc (fun _ _ => (lowLabel_range _ _).1)
    intro x _ he
    have h₁ := label_quadratic a.curve (hm.trans_le a.2.1) a.2.2.1 z x
    have h₂ : |deriv (sampleLabel c k) z*(x-z)| ≤ |deriv (sampleLabel c k) z| * h := by
      rw [abs_mul]
      gcongr
      linarith
    have h₃ : (x-z)^2 ≤ h^2 := by
      rw [← sq_abs]
      gcongr
      linarith
    apply le_of_eq
    symm
    apply lowLabel_full (by positivity)
    rw [abs_le] at ht h₂ ⊢
    constructor
    · linarith only [h₁.1,h₂.1,h₃,ht.1,hs]
    · linarith only [h₁.2,h₂.2,ht.2,hs,sq_nonneg h,
        mul_nonneg (hm.trans_le a.2.1).le (sq_nonneg (x-z))]
  rw [one_mul] at hi
  exact hs₀.trans hi

theorem launch.local_gain (a : launch B m₀ c k θ) (hm : 0 < m₀)
    (hz : core c z) (hr : 0 < r) :
    1/256*localScale c k z r ≤ r*bandMass c k (address c k z) r := by
  let D := |deriv (sampleLabel c k) z|
  let q := min 1 (r/(c.w*(D+√r)))
  let d := c.w*q/8
  have hw := a.width
  have hn : 0 ≤ D := abs_nonneg _
  have hq : 0 < q := by unfold q; positivity
  have hd : 0 < d := by unfold d; positivity
  have hd₁ : d ≤ c.w := by
    unfold d
    linarith only [hw,mul_le_of_le_one_right hw.le (show q ≤ 1 from min_le_left _ _)]
  have he : d*(D+√r) ≤ r/8 := by
    have hh := (le_div_iff₀ (by positivity : 0 < c.w*(D+√r))).mp
      (show q ≤ r/(c.w*(D+√r)) from min_le_right _ _)
    unfold d
    linarith only [hh]
  have hs : d ≤ √r := by
    apply (mul_le_mul_iff_left₀ (sqrt_pos.mpr hr)).mp
    linarith only [he,mul_nonneg hd.le hn,Real.mul_self_sqrt hr.le,hr]
  have hu : |z-c.d| ≤ rangeRadius c (1/2) := by
    simpa only [core,rangeRadius,show (1:ℝ)-1/2 = 1/2 by norm_num] using hz
  have hi := a.window_gain hm (by norm_num) (by norm_num) hu hr
    (t := address c k z) (by rw [cut_address,sub_self,abs_zero]; positivity)
    hd hd₁ ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hs) hd.le).trans he)
  rw [show d/c.w = q/8 by unfold d; field_simp] at hi
  change 1/256*(r*q) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hi hr.le]

theorem launch.band_gain (a : launch B m₀ c k θ) (hm : 0 < m₀)
    (hl : 0 < τ) (hu : τ ≤ 1) (hz : |z-c.d| ≤ rangeRadius c τ)
    (hr : 0 < r) (ht : |sampleLabel c k z-cut c t| ≤ r/8) :
    τ/640*peakScale c k r ≤ r*bandMass c k t r := by
  let q := r/(r+spread c k)
  let d := c.w*q/40
  have hw := a.width
  have hs := a.spread_pos
  have hq : 0 < q := by unfold q; positivity
  have he : q*(r+spread c k) = r := div_mul_cancel₀ _ (by positivity)
  have hd : 0 < d := by unfold d; positivity
  have hd₁ : d ≤ c.w := by
    have hu : q ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    unfold d
    linarith only [hw,mul_le_of_le_one_right hw.le hu]
  have hv : |deriv (sampleLabel c k) z|+d ≤ 5*(c.w+|deriv (sampleLabel c k) c.d|) := by
    linarith only [abs_sub_abs_le_abs_sub (deriv (sampleLabel c k) z)
      (deriv (sampleLabel c k) c.d),abs_nonneg (deriv (sampleLabel c k) c.d),
      a.slope_change hm z c.d,hz,(range_width c hl.le hu).2,hd₁,a.2.2.2]
  have hh : d*(|deriv (sampleLabel c k) z|+d) ≤ r/8 := by
    refine (mul_le_mul_of_nonneg_left hv hd.le).trans ?_
    unfold d
    unfold spread at he
    linarith only [he,mul_pos hq hr]
  have hi := a.window_gain hm hl hu hz hr ht hd hd₁ hh
  rw [show d/c.w = q/40 by unfold d; field_simp] at hi
  rw [show peakScale c k r = r*q by unfold peakScale q; ring]
  linarith only [mul_le_mul_of_nonneg_left hi hr.le]

end Fusion.Geometry.Strip
