module

public import Fusion.Geometry.BeamWidth
public import Fusion.Geometry.BeamMidpoint

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Beam

open Set Real Transport Island

open MeasureTheory CellTest Probe

variable {B : FlightBox} {c : Cell} {F G : Flux c}
    {k θ β e ω ω' x y u v p b t h δ C q s m : ℝ}

def inletCost (B : FlightBox) : ℝ := 2+B.Ω*excursion B*(1+1/B.l)/2

theorem entry_spread (hc : B.contains c k θ) (he : |e| = 1) (hw : |ω| ≤ B.Ω)
    (hb : 1 ≤ β) (hh : 0 ≤ h) (hf : feed c k t h) (hx : |x-c.d| ≤ c.w+c.b) :
    |shifted c e β ω (entry c k x)-shifted c e β ω (entry c k c.d)| ≤
      inletCost B * width B c β h := by
  have hp := zero_lt_one.trans_le hb
  have ho := B.drive
  have hr := B.span
  have hq := B.depth
  have hu : 0 ≤ excursion B := by unfold excursion; positivity
  have ht := (travel_gap hc he hh hf hx (at_middle c)).trans
    (mul_le_mul_of_nonneg_left (width_sqrt B c hb hh) hu)
  unfold shifted inletCost
  rw [add_sub_add_comm,← sub_div,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_mul,abs_mul,he,one_mul,abs_of_pos (by positivity : 0 < 2*β)]
  have hi := div_le_div_of_nonneg_right (mul_le_mul hw ht (abs_nonneg _) ho)
    (by positivity : 0 ≤ 2*β)
  refine (add_le_add (feed_gap hf hx (at_middle c)) hi).trans ?_
  have hi' := width_feed B c hp h
  have hv : B.Ω*(excursion B*((1+1/B.l)*β*width B c β h))/(2*β) =
      B.Ω*excursion B*(1+1/B.l)/2*width B c β h := by field_simp
  rw [hv,add_mul]
  exact add_le_add (by linarith only [hi']) le_rfl

theorem shift_tilt (c : Cell) (e β ω b m : ℝ) (z : ℝ × ℝ) :
    tiltField c e (slope b e β ω) b (b*m) z =
    b*(shifted c e β ω z-m)+stream c e z := by
  unfold tiltField shifted slope
  ring

def budget (B : FlightBox) (δ : ℝ) : ℝ :=
  exp (δ*inletCost B+2*(B.R^2+B.Q^2))

theorem input_bound (hc : B.contains c k θ) (he : |e| = 1) (hw : |ω| ≤ B.Ω)
    (hb : 1 ≤ β) (hh : 0 ≤ h) (hf : feed c k t h) (hs : |b| = δ/width B c β h) :
    let m₀ := shifted c e β ω (entry c k c.d)
    bentInput c k (fun x y => exp (tiltField c e (slope b e β ω) b (b*m₀) (x,y))) ≤
      budget B δ := by
  intro m₀
  have hz := width_pos B c (zero_lt_one.trans_le hb) hh
  have hu := (tilt_smooth c e (slope b e β ω) b (b*m₀)).exp.continuous
  refine (c.incident_compare (hu.comp (c.bent_continuous k))
    (continuous_const (y := budget B δ)) ?_).trans_eq (c.incident_const _)
  intro x hx
  obtain ⟨hl,hr⟩ := hc.2.2.2.1.2.2.2 x hx
  have hm := (stream_range he hl hr).2
  rw [Cell.diameterSq,hc.1,hc.2.1] at hm
  have ht := mul_le_mul_of_nonneg_left (entry_spread hc he hw hb hh hf hx) (abs_nonneg b)
  rw [← abs_mul, hs] at ht
  rw [show δ/width B c β h*(inletCost B*width B c β h) = δ*inletCost B by field_simp] at ht
  change exp (tiltField c e (slope b e β ω) b (b*m₀) (entry c k x)) ≤ _
  rw [shift_tilt]
  exact exp_le_exp.mpr (add_le_add ((le_abs_self _).trans ht) hm)

end Fusion.Geometry.Beam
