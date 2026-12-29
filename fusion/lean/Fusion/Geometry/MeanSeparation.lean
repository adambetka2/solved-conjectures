module

public import Fusion.Geometry.MeanShift

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open Strip

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}
variable {d q l D a α K β₀ w₀ : ℝ}
variable {Y y₀ y₁ τ C : ℝ} {μ : Landing c} {g H H' : ℝ → ℝ}

theorem centered.shoulder (p : O.centered j c) (hm : O.highest (O.benchMean j c) y₀)
    (hh : 0 < h) (z : ℝ)
    (hz : ∀ x, |x-c.d| ≤ c.w+c.b → c.w/32 ≤ |x-z| →
      O.arrival j c x ≤ O.linear y₀-h) : False := by
  let f := slab c (c.w/32) z
  let t := O.linear y₀
  have hw : 0 < c.w := p.jitter.symm ▸ p.width
  have hp : 0 < c.w/32 := by positivity
  have hc : Continuous f := slab_continuous _ _ _
  have hf : c.incident f ≤ 1/8 := slab_mass z hp (by norm_num) (Or.inl (by linarith))
  have hi : c.incident (fun x => h/6-h*f x) ≤ O.meanGrade j c (t-h)-O.meanGrade j c t := by
    rw [meanGrade,meanGrade,← c.incident_sub (arrival_cont p.mem _ _) (arrival_cont p.mem _ _)]
    refine c.incident_compare (continuous_const.sub (continuous_const.mul hc))
      ((arrival_cont p.mem _ _).sub (arrival_cont p.mem _ _)) fun x hx => ?_
    have hq : h/6 ≤ h*O.arrival j c x := by
      linarith only [mul_le_mul_of_nonneg_left (p.meter_margin x).1 hh.le]
    rcases le_total |x-z| (c.w/32) with h'|h'
    · have h₁ : min t (O.arrival j c x)-h ≤ min (t-h) (O.arrival j c x) :=
        le_min (sub_le_sub (min_le_left _ _) le_rfl)
          ((sub_le_self _ hh.le).trans (min_le_right _ _))
      rw [show f x = 1 from slab_one _ hp (Or.inl h')]
      unfold green
      linarith only [h₁,hq]
    have h₁ : O.arrival j c x ≤ t-h := hz x hx h'
    have hn : 0 ≤ f x := (lowLabel_range _ _).1
    unfold green
    rw [min_eq_right h₁,min_eq_right (h₁.trans (sub_le_self t hh.le))]
    linarith only [hq,mul_nonneg hh.le hn]
  rw [c.incident_sub continuous_const (show Continuous (fun x => h*f x) from continuous_const.mul hc),
    c.incident_const,c.incident_scale] at hi
  have he : O.meanGrade j c (t-h) ≤ O.meanGrade j c t := mean_max p.mem hm _
  linarith only [hi,he,hh,mul_le_mul_of_nonneg_left hf hh.le]

theorem centered.separated (p : O.centered j c) (hm : O.highest (O.benchMean j c) y₀) :
    O.w^2/8192 ≤ O.crest j-O.plate j y₀ := by
  obtain ⟨z,hz⟩ := p.zero
  by_contra! h
  have hw := p.width
  have hr := O.H.span
  let d := O.w^2/8192
  have hd : 0 < d := by unfold d; positivity
  apply p.shoulder hm (by positivity : 0 < d/(30*O.H.R^2)) z
  intro x hx hh
  rw [p.jitter] at hh
  have hu : (O.w/32)^2 ≤ (x-z)^2 := (pow_le_pow_left₀ (by positivity) hh 2).trans_eq (sq_abs _)
  refine le_sub_iff_add_le.mpr (p.below hm.1 hx hd.le ?_)
  unfold d
  linarith only [hu,h,(hz.quadratic x).1]

theorem centered.peak_sensitivity (p : O.centered j c) (hm : O.highest (O.benchMean j c) y₀)
    (hs : 0 < s) : O.spotRate s (O.gap j y₀) ≤ 128*O.peakRate s := by
  have hw := p.width
  have he : O.w/128 ≤ √(s+O.gap j y₀) := by
    apply Real.le_sqrt_of_sq_le
    unfold gap
    linarith only [hs,p.separated hm,le_abs_self (O.crest j-O.plate j y₀),sq_nonneg O.w]
  rw [spotRate,peakRate,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ s^2*O.w),
    show 0 ≤ s^3 by positivity]

end Fusion.Geometry.Optic
