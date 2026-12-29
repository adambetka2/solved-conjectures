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

def atGrade (c : Cell) (v : ℝ) := part (c.R*c.Q) v

theorem atGrade_cut (c : Cell) (v : ℝ) : cut c (atGrade c v) = v := by
  have := c.span
  have := c.depth
  unfold cut atGrade part
  field_simp
  ring

theorem field_mass (O : Optic) (c : Cell) (v d : ℝ) :
    O.fieldMass c v d = bandMass c O.k (atGrade c v) d := by
  rw [bandMass,atGrade_cut]
  rfl

theorem mass_pos (O : Optic) (c : Cell) (v d : ℝ) : 0 ≤ O.fieldMass c v d := by
  rw [field_mass]
  exact Strip.label_mass _ _ _ _

theorem centered.no_band (p : O.centered j c) (hm : O.highest (O.benchMean j c) y₀)
    (hy : y ∈ O.extent) (hd : 0 < d)
    (he : ∀ x, |x-c.d| ≤ rangeRadius c (1/128) → d/8 < |sampleLabel c O.k x-O.plate j y|) :
    1/(15360*O.H.R^2)*d ≤ O.benchMean j c y₀-O.benchMean j c y := by
  have hr := O.H.span
  let h := d/8/(30*O.H.R^2)
  have hh : 0 < h := by unfold h; positivity
  have hw := (range_width c (τ := 1/128) (by norm_num) (by norm_num)).2
  rw [show 1/(15360*O.H.R^2)*d = h/64 by unfold h; ring]
  have hu := missing_band c O.k (atGrade c (O.plate j y)) (rangeRadius c (1/128)) hd
    (by rw [atGrade_cut]; exact he)
  rw [atGrade_cut] at hu
  rcases hu with hu|hu
  · apply p.retained hm hh (u := O.linear y-h) (by rw [sub_right_comm,sub_self,zero_sub,
      abs_neg,abs_of_pos hh])
    intro x hx
    have hs : O.arrival j c x ≤ O.linear y-h := le_sub_iff_add_le.mpr
      (p.below hy (hx.trans hw) (by positivity) (le_sub_iff_add_le.mp (hu x hx)))
    unfold green
    rw [min_eq_right hs,min_eq_right (hs.trans (sub_le_self _ hh.le))]
    linarith only [mul_le_mul_of_nonneg_right (p.meter_margin x).1 hh.le,hh]
  apply p.retained hm hh (u := O.linear y+h) (by rw [add_sub_cancel_left,abs_of_pos hh])
  intro x hx
  have hs : O.linear y+h ≤ O.arrival j c x := p.above hy (hx.trans hw) (by positivity) (hu x hx)
  unfold green
  rw [min_eq_left hs,min_eq_left ((le_add_of_nonneg_right hh.le).trans hs)]
  linarith only [mul_le_mul_of_nonneg_right (p.meter_margin x).2 hh.le,hh]

theorem centered.spread_bound (p : O.centered j c) (hd : 0 < d) :
    O.peakRate d ≤ 2*peakScale c O.k d := by
  have hp := (p.launch le_rfl).spread_pos
  have h : Strip.spread c O.k ≤ 2*O.w^2 := by
    rw [Strip.spread,p.jitter]
    linarith only [mul_le_mul_of_nonneg_left p.slope O.smear,sq_nonneg O.w]
  rw [peakRate,peakScale,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg d),show 0 ≤ d^3 by positivity]

def coverageFactor (R : ℝ) := min (1/163840) (1/(15360*R^2))

theorem coverage_pos (hr : 0 < r) : 0 < coverageFactor r := by
  unfold coverageFactor
  positivity

theorem centered.coverage (p : O.centered j c) (hm : O.highest (O.benchMean j c) y₀)
    (hy : y ∈ O.extent) (hd : 0 < d) :
    coverageFactor O.H.R*O.peakRate d ≤ O.benchMean j c y₀-O.benchMean j c y+
      d*O.fieldMass c (O.plate j y) d := by
  have hn : 0 ≤ O.peakRate d := by unfold peakRate; positivity
  by_cases hh : ∃ x, |x-c.d| ≤ rangeRadius c (1/128) ∧ |sampleLabel c O.k x-O.plate j y| ≤ d/8
  · obtain ⟨x,hx,he⟩ := hh
    have hu := (p.launch le_rfl).band_gain (by norm_num) (by norm_num) (by norm_num)
      hx hd (t := atGrade c (O.plate j y)) (by rwa [atGrade_cut])
    rw [field_mass]
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hn).trans ?_
    have he' : O.benchMean j c y ≤ O.benchMean j c y₀ := hm.2 hy
    linarith only [he',hu,p.spread_bound hd]
  push Not at hh
  have hu : O.peakRate d ≤ d := by
    rw [peakRate,div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg hd.le (sq_nonneg O.w)]
  have hr := O.H.span
  exact (mul_le_mul (min_le_right _ _) hu hn (by positivity)).trans
    ((p.no_band hm hy hd hh).trans (le_add_of_nonneg_right (mul_nonneg hd.le (O.mass_pos _ _ _))))

end Fusion.Geometry.Optic
