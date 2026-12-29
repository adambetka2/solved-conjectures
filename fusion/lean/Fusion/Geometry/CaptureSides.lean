module

public import Fusion.Geometry.CaptureAxes

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Flight

open Set Real Transport Island

open MeasureTheory CellTest Gate Filter Topology

variable {c : Cell} {F : Flux c} {d : DriveRange} {v : Flow c} {M : Margins}
    {k θ β ω e b w x y q r : ℝ}

namespace Margins

theorem primary_smooth (hm : M.valid) (d : DriveRange) : ContDiff ℝ 2 (M.primary d) :=
  axial_smooth _ (inlet_smooth hm.1 M.n) contDiff_const

theorem flank_smooth (M : Margins) (c : Cell) (d : DriveRange) :
    ContDiff ℝ 2 (M.flank c d) := axial_smooth _ contDiff_const (side_regular M.m _)

theorem primary_feed (hm : M.valid) (hf : M.fed c d k) :
    1-M.back ≤ bentInput c k (fun x y => M.primary d (x,y)) := by
  refine (c.incident_const _).symm.le.trans (c.incident_compare continuous_const
    ((primary_smooth hm d).continuous.comp (c.bent_continuous k)) ?_)
  intro x hx
  have hh := inlet_feed hm (hf x hx).1
  by_cases he : d.e = 1 <;> simpa [primary,Island.axial,he,axes] using hh

theorem flank_feed (hm : M.valid) (hf : M.fed c d k) :
    bentInput c k (fun x y => M.flank c d (x,y)) ≤ (M.Y/(sideWidth c d.e))^M.m := by
  have hq := (side_width d.e c).1
  have he := hm.2.2.2.2.2.2
  rw [div_pow]
  refine (c.incident_compare ((M.flank_smooth c d).continuous.comp (c.bent_continuous k))
    continuous_const ?_).trans (c.incident_const _).le
  intro x hx
  have hh := div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (hf x hx).2 M.m) (pow_nonneg hq.le M.m)
  rw [he.pow_abs] at hh
  by_cases h : d.e = 1 <;> simpa [flank,Island.axial,axes,sideTest,h] using hh

theorem primary_output (hm : M.valid) (F : Flux c) (d : DriveRange) :
    F.output (M.primary d) ≤ F.total-backLoss F d.e := by
  have hl {u : ℝ} (μ : FiniteMeasure (Segment u)) :
      Transport.trace μ (inlet M.α M.n) ≤ load μ := by
    refine (le_abs_self _).trans ((trace_bound (C := 1) μ ?_).trans (one_mul _).le)
    intro x _
    obtain ⟨hl,hu⟩ := inlet_range hm.1 M.n x
    rwa [abs_of_nonneg hl]
  have hr := c.span
  have hq := c.depth
  have ha := hm.1
  by_cases he : d.e = 1
  · simp only [Flux.output,primary,Island.axial,backLoss,he,ite_true,add_zero,trace_const,
      inlet_zero ha M.n (by linarith : -c.R ≤ M.α),mul_zero,Flux.total,Flux.escape]
    linarith only [mul_le_of_le_one_right (load_nonneg F.plus) (inlet_range ha M.n c.R).2,
      hl F.high,hl F.low]
  simp only [Flux.output,primary,Island.axial,backLoss,ite_eq_right he,add_zero,trace_const,
    inlet_zero ha M.n (by linarith : -c.Q ≤ M.α),mul_zero,Flux.total,Flux.escape]
  linarith only [mul_le_of_le_one_right (load_nonneg F.high) (inlet_range ha M.n c.Q).2,
    hl F.plus,hl F.minus]

theorem flank_output (hm : M.valid) (F : Flux c) (d : DriveRange) :
    crossLoss F d.e ≤ F.output (M.flank c d) := by
  have he := hm.2.2.2.2.2.2
  have hn {u : ℝ} (μ : FiniteMeasure (Segment u)) (q : ℝ) (hq : 0 < q) :
      0 ≤ Transport.trace μ (sideTest M.m q) :=
    trace_nonneg μ fun t => by
      rw [sideTest,← he.pow_abs t]
      positivity
  have hh {q : ℝ} (hq : 0 < q) : sideTest M.m q q = 1 ∧ sideTest M.m q (-q) = 1 := by
    simp [sideTest,he.neg_pow,pow_ne_zero _ hq.ne']
  by_cases h : d.e = 1
  · simp only [Flux.output,flank,Island.axial,sideWidth,crossLoss,h,ite_true,zero_add,
      (hh c.depth).1,(hh c.depth).2,trace_const,mul_one,Flux.escape]
    linarith only [hn F.plus _ c.depth,hn F.minus _ c.depth]
  simp only [Flux.output,flank,Island.axial,sideWidth,crossLoss,ite_eq_right h,zero_add,
    (hh c.span).1,(hh c.span).2,trace_const,mul_one]
  linarith only [hn F.high _ c.span,hn F.low _ c.span]

end Margins

end Fusion.Geometry.Flight
