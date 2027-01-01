module

public import Fusion.Geometry.ThermalCore

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Strip

open Set Real Transport Island

open CellTest MeasureTheory

variable {B : FlightBox} {c : Cell} {m₀ k θ t t₀ r x z h u τ : ℝ}

theorem green_mid (t t₀ y : ℝ) :
    0 ≤ 2*green ((t+t₀)/2) y-green t₀ y-green t y ∧
    |t-t₀|/2-|y-(t+t₀)/2| ≤ 2*green ((t+t₀)/2) y-green t₀ y-green t y := by
  have hh : min t₀ y+min t y ≤ (t+t₀)/2+y-|t-t₀|/2 := by
    rcases le_total t₀ t with hl|hl
    · rw [abs_of_nonneg (sub_nonneg.mpr hl)]
      linarith only [min_le_left t₀ y,min_le_right t y]
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith only [min_le_left t y,min_le_right t₀ y]
  unfold green
  rcases le_total ((t+t₀)/2) y with hl|hl
  · rw [min_eq_left hl,abs_of_nonneg (sub_nonneg.mpr hl)]
    constructor
    · linarith only [min_le_left t y,min_le_left t₀ y]
    · linarith only [hh]
  rw [min_eq_right hl,abs_of_nonpos (sub_nonpos.mpr hl)]
  constructor
  · linarith only [min_le_right t y,min_le_right t₀ y]
  · linarith only [hh]

theorem mid_cost (hr : 0 < r) (he : |cut c t-cut c t₀| = 2*r) (k x : ℝ) :
    r/(4*(c.R*c.Q))*lowLabel (r/4) (sampleLabel c k x-cut c ((t+t₀)/2)) ≤
      2*green ((t+t₀)/2) (address c k x)-green t₀ (address c k x)-green t (address c k x) := by
  have hp := area_pos c
  obtain ⟨hl,hu⟩ := green_mid t t₀ (address c k x)
  rcases le_total (r/2) |sampleLabel c k x-cut c ((t+t₀)/2)| with h|h
  · rw [lowLabel_zero (by positivity) (by linarith),mul_zero]
    exact hl
  refine (mul_le_of_le_one_right (by positivity) (lowLabel_range _ _).2).trans (le_trans ?_ hu)
  rw [cut_diff,abs_mul,abs_of_pos (by positivity : 0 < 2*(c.R*c.Q))] at he
  rw [← cut_address c k x,cut_diff,abs_mul,abs_of_pos (by positivity : 0 < 2*(c.R*c.Q))] at h
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [he,h])

theorem mid_mass (hr : 0 < r) (he : |cut c t-cut c t₀| = 2*r) (k : ℝ) :
    r*bandMass c k ((t+t₀)/2) r ≤ 4*(c.R*c.Q)*
      (2*ambient c k ((t+t₀)/2)-ambient c k t₀-ambient c k t) := by
  let m := (t+t₀)/2
  let f x := lowLabel (r/4) (sampleLabel c k x-cut c m)
  let g s x := green s (address c k x)
  have hc : Continuous f := (lowLabel_cont _).comp ((label_continuous _ _).sub continuous_const)
  have hg (s : ℝ) : Continuous (g s) := inlet_cont c k s
  have hh : Continuous (fun x => 2*g m x) := continuous_const.mul (hg m)
  have hi : Continuous (fun x => 2*g m x-g t₀ x) := hh.sub (hg t₀)
  have hw : c.incident (fun x => r/(4*(c.R*c.Q))*f x) ≤
      c.incident (fun x => 2*g m x-g t₀ x-g t x) :=
    c.incident_compare (continuous_const.mul hc) (hi.sub (hg t)) fun x _ => mid_cost hr he k x
  rw [c.incident_scale,c.incident_sub hi (hg t),c.incident_sub hh (hg t₀),
    c.incident_scale,div_mul_eq_mul_div] at hw
  have hp := area_pos c
  rw [mul_comm (4*(c.R*c.Q))]
  exact (div_le_iff₀ (by positivity)).mp hw

def gapFactor (B : FlightBox) := bandFactor B/(4*(1+4*(B.R*B.Q)))

theorem gapFactor_pos (B : FlightBox) : 0 < gapFactor B := by
  have := B.span
  have := B.depth
  have := bandFactor_pos B
  unfold gapFactor
  positivity

theorem launch.inlet_gap (a : launch B m₀ c k θ) (hm : 0 < m₀)
    (ht : hottest (ambient c k) t₀) (t : ℝ) :
    gapFactor B*peakScale c k |cut c t-cut c t₀| ≤ ambient c k t₀-ambient c k t := by
  have hp := area_pos c
  have hs := a.spread_pos
  rcases eq_or_ne (cut c t-cut c t₀) 0 with hz|hz
  · rw [hz,abs_zero,peakScale,zero_pow (by decide : 2 ≠ 0),zero_div,mul_zero]
    exact sub_nonneg.mpr (a.all_max ht t)
  let r := |cut c t-cut c t₀|/2
  have hr : 0 < r := half_pos (abs_pos.mpr hz)
  have he : |cut c t-cut c t₀| = 2*r := by unfold r; ring
  have hu : peakScale c k (2*r) ≤ 4*peakScale c k r := by
    unfold peakScale
    rw [← mul_div_assoc (4:ℝ),div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [pow_pos hr 3]
  let d := ambient c k t₀-ambient c k t
  let e := ambient c k t₀-ambient c k ((t+t₀)/2)
  have h₁ : 0 ≤ e := sub_nonneg.mpr (a.all_max ht _)
  have h₂ : r*bandMass c k ((t+t₀)/2) r ≤ 4*(c.R*c.Q)*(d-2*e) :=
    (mid_mass hr he k).trans_eq (by unfold d e; ring)
  have h₃ : 0 ≤ d-2*e := nonneg_of_mul_nonneg_right
    ((mul_nonneg hr.le (label_mass _ _ _ _)).trans h₂) (by positivity)
  have h₄ : bandFactor B*peakScale c k r ≤ e+r*bandMass c k ((t+t₀)/2) r :=
    a.deficit hm ht _ hr
  rw [gapFactor,he,← a.area,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  change _ ≤ d*_
  linarith only [mul_le_mul_of_nonneg_left hu (bandFactor_pos B).le,h₁,h₂,h₃,h₄,
    mul_nonneg hp.le h₁]

theorem launch.unique_peak (a : launch B m₀ c k θ) (hm : 0 < m₀) :
    ∃! t, hottest (ambient c k) t := by
  obtain ⟨t,ht⟩ := a.inlet_max
  refine ⟨t,ht,fun u hu => ?_⟩
  have hp := area_pos c
  by_contra he
  have hv : cut c u-cut c t ≠ 0 := by
    rw [cut_diff]
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr he)
  have hs := a.spread_pos
  have hf : 0 < peakScale c k |cut c u-cut c t| := by
    unfold peakScale
    positivity
  exact (not_lt.mpr (a.all_max hu t)) (sub_pos.mp ((mul_pos (gapFactor_pos B) hf).trans_le
    (a.inlet_gap hm ht u)))

end Fusion.Geometry.Strip
