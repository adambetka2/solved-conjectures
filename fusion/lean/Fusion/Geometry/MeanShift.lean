module

public import Fusion.Geometry.MeanPlate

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

theorem grade_shift (hj : j ∈ Icc O.lo O.hi) (hx : x ∈ O.extent) (hy : y ∈ O.extent)
    (hd : 0 ≤ d) (he : O.plate j x+d ≤ O.plate j y) :
    O.linear x+d/(30*O.H.R^2) ≤ O.linear y := by
  have hr := O.H.span
  have hxy := ((plate_strict hj).le_iff_le hx hy).mp ((le_add_of_nonneg_right hd).trans he)
  rw [← le_sub_iff_add_le',linear_difference hy hx,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh : d ≤ 5*O.H.R*(y-x) := by linarith only [he,(plate_step hj hx hy hxy).2]
  linarith only [mul_le_mul_of_nonneg_right hh hr.le]

theorem centered.below (p : O.centered j c) (hy : y ∈ O.extent) (hx : |x-c.d| ≤ c.w+c.b)
    (hd : 0 ≤ d) (he : sampleLabel c O.k x+d ≤ O.plate j y) :
    O.arrival j c x+d/(30*O.H.R^2) ≤ O.linear y := by
  refine grade_shift p.mem (foot_mem p.mem _) hy hd ?_
  rwa [foot_exact p.mem (raw_cap p.mem p.matchCell hx)]

theorem centered.above (p : O.centered j c) (hy : y ∈ O.extent) (hx : |x-c.d| ≤ c.w+c.b)
    (hd : 0 ≤ d) (he : O.plate j y+d ≤ sampleLabel c O.k x) :
    O.linear y+d/(30*O.H.R^2) ≤ O.arrival j c x := by
  refine grade_shift p.mem hy (foot_mem p.mem _) hd ?_
  rwa [foot_exact p.mem (raw_cap p.mem p.matchCell hx)]

theorem centered.meter_margin (p : O.centered j c) (x : ℝ) :
    O.arrival j c x ∈ Icc (1/6) (5/6) := reading_margin p.mem _

theorem centered.retained (p : O.centered j c) (hm : O.highest (O.benchMean j c) y₀)
    (hh : 0 < h) (hd : |u-O.linear y| = h)
    (hf : ∀ x, |x-c.d| ≤ rangeRadius c (1/128) →
      h/32 ≤ green u (O.arrival j c x)-green (O.linear y) (O.arrival j c x)) :
    h/64 ≤ O.benchMean j c y₀-O.benchMean j c y := by
  let B := O.box 0 le_rfl
  have he : Strip.margin B = 1/32 := by
    change min (1/4) (O.H.R/16/(2*O.H.R)) = 1/32
    have := O.H.span
    rw [show O.H.R/16/(2*O.H.R) = 1/32 by field_simp; norm_num]
    norm_num
  refine le_trans ?_ (sub_le_sub (mean_max p.mem hm u) le_rfl)
  rw [mean_formula,meanGrade,meanGrade,← c.incident_sub (arrival_cont p.mem _ _) (arrival_cont p.mem _ _),
    show h/64 = Strip.margin B*h/2 by rw [he]; ring]
  refine retained_gain ((arrival_cont p.mem _ _).sub (arrival_cont p.mem _ _)) hh ?_ ?_
  · rw [he,show (1:ℝ)/32/4 = 1/128 by norm_num]
    intro x hx
    linarith only [hf x hx]
  intro x _
  have hi := (abs_le.mp (green_displacement (O.arrival_mem j c x) u (O.linear y))).1
  rwa [hd] at hi

end Fusion.Geometry.Optic
