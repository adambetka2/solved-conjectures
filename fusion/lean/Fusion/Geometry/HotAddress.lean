module

public import Fusion.Geometry.ThermalFocus
public import Fusion.Geometry.GreenCharge
public import Fusion.Transport.SourceTail
public import Fusion.Transport.EdgeSlope

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Strip

open Set Real Transport Island

open CellTest MeasureTheory

variable {B : FlightBox} {c : Cell} {m₀ k θ t t₀ r x z h u τ : ℝ}

def margin (B : FlightBox) := min (1/4) (B.l/(2*B.R))

theorem margin_range (B : FlightBox) : 0 < margin B ∧ margin B ≤ 1/4 := by
  have := B.pad
  have := B.span
  exact ⟨by unfold margin; positivity, min_le_left _ _⟩

theorem launch.width (a : launch B m₀ c k θ) : 0 < c.w := c.width.trans_le a.2.2.2

theorem launch.curve (a : launch B m₀ c k θ) : 0 < k := a.1.2.2.2.1.1

theorem launch.area (a : launch B m₀ c k θ) : c.R*c.Q = B.R*B.Q := by
  rw [a.1.1,a.1.2.1]

theorem area_pos (c : Cell) : 0 < c.R*c.Q := mul_pos c.span c.depth

theorem launch.spread_pos (a : launch B m₀ c k θ) : 0 < spread c k := by
  have := a.width
  unfold spread
  positivity

theorem peak_nonneg (c : Cell) (k : ℝ) (hr : 0 ≤ r) : 0 ≤ peakScale c k r := by
  have := c.thickness
  unfold peakScale spread
  positivity

theorem launch.grade (a : launch B m₀ c k θ) (hx : |x-c.d| ≤ c.w+c.b) :
    1/2 ≤ address c k x ∧ address c k x ≤ 1-margin B := by
  let X := bentX k x (c.sourceY x)
  let Y := bentY k x (c.sourceY x)
  obtain ⟨hl,hh,hd,hq⟩ := a.1.2.2.2.2.2 x hx
  have hp : 0 < X := B.pad.trans_le hl
  have hy : 0 < Y := B.pad.trans_le hd
  have hu : X ≤ c.R-B.l := le_sub_iff_add_le.mpr hh
  have hv : Y ≤ c.Q := by change Y + B.l ≤ c.Q at hq; linarith [B.pad]
  have hw := mul_le_mul hu hv hy.le (hp.le.trans hu)
  have he := area_pos c
  change 1/2 ≤ (1+X*Y/(c.R*c.Q))/2 ∧ (1+X*Y/(c.R*c.Q))/2 ≤ 1-margin B
  constructor
  · linarith [div_nonneg (mul_pos hp hy).le he.le]
  have hm : margin B ≤ B.l/(2*c.R) := by rw [a.1.1]; exact min_le_right _ _
  have hb : 2*margin B*c.R ≤ B.l := by
    linarith [(le_div_iff₀ (by linarith [c.span] : 0 < 2*c.R)).mp hm]
  have hi : X*Y/(c.R*c.Q) ≤ 1-2*margin B := (div_le_iff₀ he).mpr
    (by linarith only [hw,mul_le_mul_of_nonneg_right hb c.depth.le])
  linarith

theorem launch.address_mem (a : launch B m₀ c k θ) (hx : |x-c.d| ≤ c.w+c.b) :
    address c k x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hl,hu⟩ := a.grade hx
  exact ⟨by linarith, by linarith [(margin_range B).1]⟩

theorem cut_address (c : Cell) (k x : ℝ) : cut c (address c k x) = sampleLabel c k x := by
  have := c.span
  have := c.depth
  unfold cut address part
  field_simp
  ring

theorem cut_diff (c : Cell) (t u : ℝ) : cut c t-cut c u = 2*(c.R*c.Q)*(t-u) := by
  unfold cut
  ring

theorem address_cont (c : Cell) (k : ℝ) : Continuous (address c k) := by
  have := label_continuous c k
  unfold address part
  fun_prop

theorem inlet_cont (c : Cell) (k t : ℝ) : Continuous (fun x => green t (address c k x)) :=
  (green_continuous t).comp (address_cont c k)

theorem inlet_value (c : Cell) (k t : ℝ) :
    ambient c k t = c.incident (fun x => green t (address c k x)) := rfl

theorem green_displacement {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (t u : ℝ) :
    |green t y-green u y| ≤ |t-u| := by
  simpa only [green,min_comm y,mul_comm y] using green_cost hy t u

theorem launch.inlet_max (a : launch B m₀ c k θ) : ∃ t, hottest (ambient c k) t := by
  have hh (t u : ℝ) : -|t-u| ≤ ambient c k t-ambient c k u := by
    rw [inlet_value,inlet_value,← c.incident_sub (inlet_cont _ _ _) (inlet_cont _ _ _)]
    exact c.incident_floor ((inlet_cont _ _ _).sub (inlet_cont _ _ _))
      fun _ hx => (abs_le.mp (green_displacement (a.address_mem hx) t u)).1
  have hc : LipschitzWith 1 (ambient c k) := by
    refine LipschitzWith.of_dist_le_mul fun t u => ?_
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
    exact abs_le.mpr ⟨hh t u,by have := hh u t; rw [abs_sub_comm u] at this; linarith⟩
  obtain ⟨t,ht,he⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hc.continuous.continuousOn
  exact ⟨t,ht,he⟩

theorem launch.all_max (a : launch B m₀ c k θ) (hm : hottest (ambient c k) t₀)
    (t : ℝ) : ambient c k t ≤ ambient c k t₀ := by
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · exact hm.2 ht
  rw [inlet_value,inlet_value]
  refine c.incident_compare (inlet_cont _ _ _) (inlet_cont _ _ _) fun x hx => ?_
  have hy := a.address_mem hx
  refine le_trans ?_ (green_range hm.1 hy).1
  unfold green
  rcases le_total t 0 with h|h
  · exact sub_nonpos.mpr ((min_le_left _ _).trans (by nlinarith [hy.2]))
  have hi := le_of_not_ge fun hu => ht ⟨h,hu⟩
  exact sub_nonpos.mpr ((min_le_right _ _).trans (by nlinarith [hy.1]))

end Fusion.Geometry.Strip
