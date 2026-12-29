module

public import Fusion.Geometry.PeakSlope

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Strip

open Set Real Transport Island

open CellTest MeasureTheory

variable {B : FlightBox} {c : Cell} {m₀ k θ t t₀ r x z h u τ : ℝ}

theorem launch.slope_change (a : launch B m₀ c k θ) (hm : 0 < m₀)
    (x y : ℝ) : |deriv (sampleLabel c k) x-deriv (sampleLabel c k) y| ≤ 2*|x-y| := by
  have he (u v : ℝ) (hu : u ≤ v) :
      |deriv (sampleLabel c k) u-deriv (sampleLabel c k) v| ≤ 2*|u-v| := by
    have hh := hm.trans_le a.2.1
    obtain ⟨hl,hr⟩ := slope_drop a.curve hh a.2.2.1 hu
    rw [abs_of_nonneg ((mul_nonneg (by positivity) (sub_nonneg.mpr hu)).trans hl),
      abs_of_nonpos (sub_nonpos.mpr hu)]
    linarith
  rcases le_total x y with h|h
  · exact he x y h
  rw [abs_sub_comm,abs_sub_comm x y]
  exact he y x h

def steepness (c : Cell) (k m₀ : ℝ) :=
  (m₀/4096)*(c.w+|deriv (sampleLabel c k) c.d|)/12

theorem launch.steep (a : launch B m₀ c k θ) (hm : 0 < m₀) :
    0 < steepness c k m₀ := by
  have := a.width
  unfold steepness
  positivity

theorem launch.near_slope (a : launch B m₀ c k θ) (hm : 0 < m₀)
    (ht : hottest (ambient c k) t) (hd : 8*r < steepness c k m₀*c.w)
    (hx : inCore c k (cut c t) r x) :
    steepness c k m₀ ≤ |deriv (sampleLabel c k) x| := by
  have hw := a.width
  have h₁ : |deriv (sampleLabel c k) c.d| ≤ |deriv (sampleLabel c k) x|+4*c.w := by
    have he := a.slope_change hm c.d x
    rw [abs_sub_comm c.d] at he
    linarith only [he,hx.1,a.2.2.2,abs_sub_abs_le_abs_sub
      (deriv (sampleLabel c k) c.d) (deriv (sampleLabel c k) x)]
  have h₂ : (m₀/4096)*(c.w+|deriv (sampleLabel c k) c.d|) ≤
      |deriv (sampleLabel c k) x|+5*(m₀/4096)*c.w := by
    have hh : m₀/4096 ≤ 1 := by linarith [a.2.1,a.2.2.1]
    linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ m₀/4096),
      mul_le_of_le_one_left (abs_nonneg (deriv (sampleLabel c k) x)) hh]
  apply (mul_le_mul_iff_left₀ hw).mp
  unfold steepness at hd ⊢
  linarith only [hd,mul_le_mul_of_nonneg_right h₂ hw.le,a.avoidance hm ht x,hx.2,
    mul_nonneg hw.le (abs_nonneg (deriv (sampleLabel c k) x))]

theorem launch.core_span (a : launch B m₀ c k θ) (hm : 0 < m₀)
    (ht : hottest (ambient c k) t) (hd : 8*r < steepness c k m₀*c.w)
    {y : ℝ} (hxy : x < y) (hx : inCore c k (cut c t) r x) (hy : inCore c k (cut c t) r y)
    (hh : 0 ≤ deriv (sampleLabel c k) x ↔ 0 ≤ deriv (sampleLabel c k) y) :
    y-x ≤ 16*r/steepness c k m₀ := by
  rw [le_div_iff₀ (a.steep hm)]
  have h₁ := mul_nonneg (hm.trans_le a.2.1).le (sq_nonneg (x-y))
  by_cases hp : 0 ≤ deriv (sampleLabel c k) x
  · have hs := a.near_slope hm ht hd hy
    rw [abs_of_nonneg (hh.mp hp)] at hs
    linarith only [mul_le_mul_of_nonneg_right hs (sub_pos.mpr hxy).le,h₁,
      (label_quadratic a.curve (hm.trans_le a.2.1) a.2.2.1 y x).2,
      (abs_le.mp (Island.core_span hy hx)).2]
  have hs := a.near_slope hm ht hd hx
  rw [abs_of_neg (not_le.mp hp)] at hs
  linarith only [mul_le_mul_of_nonneg_right hs (sub_pos.mpr hxy).le,h₁,
    (label_quadratic a.curve (hm.trans_le a.2.1) a.2.2.1 x y).2,
    (abs_le.mp (Island.core_span hx hy)).2]

theorem launch.peak_core (a : launch B m₀ c k θ) (hm : 0 < m₀)
    (ht : hottest (ambient c k) t) (hr : 0 < r) :
    coreMass c k (cut c t) r ≤ 128*r/(steepness c k m₀*c.w) := by
  let v := steepness c k m₀
  have hv : 0 < v := a.steep hm
  have hw := a.width
  rcases le_or_gt (steepness c k m₀*c.w) (8*r) with hh|hh
  · have hi := c.incident_compare (core_continuous c k (cut c t) r)
      (continuous_const (y := 1)) fun _ _ => (lowLabel_range _ _).2
    rw [Cell.incident_const] at hi
    exact hi.trans ((le_div_iff₀ (mul_pos hv hw)).mpr (by unfold v; linarith))
  have hz : labelWidth c (64*r/(v*c.w)) (2*(16*r/v)) :=
    Or.inl (le_of_eq (by field_simp; ring))
  have he := core_double (P := fun x => 0 ≤ deriv (sampleLabel c k) x) hr
    (by positivity) (by positivity) hz (fun _ _ => a.core_span hm ht hh)
  exact he.trans_eq (by unfold v; ring)

def peakFactor (m₀ : ℝ) := 1+3072/(m₀/4096)

theorem launch.peak_envelope (a : launch B m₀ c k θ) (hm : 0 < m₀)
    (ht : hottest (ambient c k) t) (hr : 0 < r) :
    r*envelope c k (cut c t) r ≤ peakFactor m₀*peakScale c k r := by
  let v := steepness c k m₀
  have hw := a.width
  have hv : 0 < v := a.steep hm
  have h₁ : envelope c k (cut c t) r ≤ 2*(128*r/(v*c.w)) := by
    refine envelope_bound _ _ _ (P := fun y w => w = 128*y/(v*c.w)) ?_ hr rfl
    rintro y _ hy rfl
    exact ⟨by positivity,a.peak_core hm ht hy,128*(4*y)/(v*c.w),le_of_eq (by ring),rfl⟩
  have h₂ : envelope c k (cut c t) r*spread c k ≤ 3072/(m₀/4096)*r := by
    have hh := (le_div_iff₀ (mul_pos hv hw)).mp
      (show envelope c k (cut c t) r ≤ 256*r/(v*c.w) from h₁.trans_eq (by ring))
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    unfold v steepness at hh
    unfold spread
    linarith only [hh]
  have hs := a.spread_pos
  rw [peakFactor,peakScale,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h₂ hr.le,
    mul_le_mul_of_nonneg_right (envelope_range c k (cut c t) r).2 (sq_nonneg r)]

end Fusion.Geometry.Strip
