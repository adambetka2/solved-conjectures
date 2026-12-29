module

public import Fusion.Geometry.CenteredExit

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Beam

open Set Real Transport Island

open MeasureTheory CellTest Probe

variable {B : FlightBox} {c : Cell} {F G : Flux c}
    {k θ β e ω ω' x y u v p b t h δ C q s m : ℝ}

theorem at_middle (c : Cell) : |c.d-c.d| ≤ c.w+c.b := by
  rw [sub_self,abs_zero]
  exact add_nonneg c.thickness c.width.le

theorem entry_pad (hc : B.contains c k θ) (hx : |x-c.d| ≤ c.w+c.b) :
    B.l ≤ (entry c k x).1 ∧ (entry c k x).1 ≤ B.R ∧
    B.l ≤ (entry c k x).2 ∧ (entry c k x).2 ≤ B.Q := by
  obtain ⟨hl,hu,hl',hu'⟩ := hc.2.2.2.2.2 x hx
  exact ⟨hl,(le_of_add_le_of_nonneg_left hu B.pad.le).trans_eq hc.1,hl',
    (le_of_add_le_of_nonneg_left hu' B.pad.le).trans_eq hc.2.1⟩

theorem middle_in (hx : |x-c.d| ≤ c.w+c.b) (hy : |y-c.d| ≤ c.w+c.b) :
    |(x+y)/2-c.d| ≤ c.w+c.b := by
  rw [abs_le] at *
  constructor <;> linarith

theorem middle_bends (hc : B.contains c k θ) (hx : |x-c.d| ≤ c.w+c.b)
    (hy : |y-c.d| ≤ c.w+c.b) :
    (entry c k x).1+(entry c k y).1 ≤ 2*(entry c k ((x+y)/2)).1 ∧
    (entry c k x).2+(entry c k y).2 ≤ 2*(entry c k ((x+y)/2)).2 := by
  let a (r : ℝ) := k*(r+c.sourceY r)
  have he : (a x+a y)/2 = a ((x+y)/2) := by unfold a Cell.sourceY; ring
  obtain ⟨hl,_,hl',_⟩ := entry_pad hc (middle_in hx hy)
  have h₀ : 0 ≤ sin (a ((x+y)/2))/k := by
    change B.l ≤ bentX k _ _ at hl
    change B.l ≤ bentY k _ _ at hl'
    unfold bentX bend at hl
    unfold bentY bend at hl'
    unfold a
    linarith only [B.pad,hl,hl']
  have hu : sin (a x)/k+sin (a y)/k ≤ 2*(sin (a ((x+y)/2))/k) := by
    rw [← add_div,sin_add_sin,he,mul_div_right_comm,mul_div_assoc]
    exact mul_le_of_le_one_right (by positivity) (cos_le_one _)
  have hh : c.sourceY ((x+y)/2) = (c.sourceY x+c.sourceY y)/2 := by unfold Cell.sourceY; ring
  unfold a at hu
  simp only [entry,Source.inputX,Source.inputY,bentX,bentY,bend]
  constructor <;> linarith only [hu,hh]

theorem middle_product (hc : B.contains c k θ) (hf : feed c k t h)
    (hx : |x-c.d| ≤ c.w+c.b) (hy : |y-c.d| ≤ c.w+c.b) :
    ((entry c k x).1-(entry c k y).1)*((entry c k y).2-(entry c k x).2) ≤ 8*h := by
  obtain ⟨hl,_,hl',_⟩ := entry_pad hc hx
  obtain ⟨hu,_,hu',_⟩ := entry_pad hc hy
  obtain ⟨hm,hm'⟩ := middle_bends hc hx hy
  have hh := mul_le_mul hm hm' (add_nonneg (B.pad.le.trans hl') (B.pad.le.trans hu'))
    ((add_nonneg (B.pad.le.trans hl) (B.pad.le.trans hu)).trans hm)
  have he (r : ℝ) (hr : |r-c.d| ≤ c.w+c.b) :
      -h ≤ (entry c k r).1*(entry c k r).2-t ∧ (entry c k r).1*(entry c k r).2-t ≤ h :=
    abs_le.mp (hf _ hr)
  linarith only [hh,(he x hx).1,(he y hy).1,(he _ (middle_in hx hy)).2]

theorem square_spread {r l : ℝ} (hl : 0 < l) (hh : 0 ≤ h)
    (hx : l ≤ x) (hxr : x ≤ r) (hy : l ≤ y) (hu : l ≤ u) (hur : u ≤ r)
    (he : |x*y-u*v| ≤ 2*h) (hm : (x-u)*(v-y) ≤ 8*h) :
    |x^2-u^2| ≤ 2*r*√(12*r/l)*√h := by
  have hx' := hl.trans_le hx
  have hu' := hl.trans_le hu
  have hr := hx'.trans_le hxr
  have ha : |x-u| ≤ 2*r := abs_le.mpr ⟨by linarith, by linarith⟩
  have hp := mul_le_mul he ha (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hp
  have hv : (x-u)^2 ≤ (12*r/l)*h := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    linarith only [(le_abs_self _).trans hp,mul_le_mul_of_nonneg_left hm hu'.le,
      mul_le_mul_of_nonneg_right hur (by positivity : 0 ≤ 8*h),
      mul_le_mul_of_nonneg_left hy (sq_nonneg (x-u))]
  have hi := sqrt_le_sqrt hv
  rw [sqrt_sq_eq_abs,sqrt_mul (by positivity)] at hi
  rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos hx' hu'),
    mul_assoc (2*r)]
  exact mul_le_mul (by linarith) hi (abs_nonneg _) (by positivity)

def excursion (B : FlightBox) : ℝ :=
  2*B.R*√(12*B.R/B.l) + 2*B.Q*√(12*B.Q/B.l)

theorem feed_gap (hf : feed c k t h) (hx : |x-c.d| ≤ c.w+c.b) (hy : |y-c.d| ≤ c.w+c.b) :
    |(entry c k x).1*(entry c k x).2-(entry c k y).1*(entry c k y).2| ≤ 2*h := by
  change |sampleLabel c k x-sampleLabel c k y| ≤ _
  rw [← sub_sub_sub_cancel_right _ _ t,two_mul]
  exact (abs_sub _ _).trans (add_le_add (hf x hx) (hf y hy))

theorem travel_gap (hc : B.contains c k θ) (he : |e| = 1) (hh : 0 ≤ h) (hf : feed c k t h)
    (hx : |x-c.d| ≤ c.w+c.b) (hy : |y-c.d| ≤ c.w+c.b) :
    |stream c e (entry c k x)-stream c e (entry c k y)| ≤ excursion B*√h := by
  obtain ⟨hl,hr,hl',hq⟩ := entry_pad hc hx
  obtain ⟨hu,hr',hu',hq'⟩ := entry_pad hc hy
  have hm := middle_product hc hf hx hy
  have ha := feed_gap hf hx hy
  have hv := square_spread B.pad hh hl hr hl' hu hr' ha hm
  have hi := square_spread (v := (entry c k y).1) B.pad hh hl' hq hl hu' hq'
    (by rwa [mul_comm (entry c k x).2,mul_comm (entry c k y).2]) (by linarith only [hm])
  rw [stream,stream,sub_sub_sub_cancel_left,← mul_sub,abs_mul,he,one_mul,abs_sub_comm]
  unfold diagonalGap excursion
  rw [sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add hv hi)

end Fusion.Geometry.Beam
