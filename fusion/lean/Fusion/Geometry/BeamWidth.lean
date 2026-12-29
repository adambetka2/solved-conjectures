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

theorem width_pos (B : FlightBox) (c : Cell) (hb : 0 < β) (hh : 0 ≤ h) :
    0 < width B c β h := by
  have := B.pad
  have := c.layer
  unfold width
  positivity

theorem width_feed (B : FlightBox) (c : Cell) (hb : 0 < β) (h : ℝ) :
    h ≤ width B c β h := by
  have := B.pad
  have := c.layer
  unfold width
  exact le_add_of_nonneg_right (by positivity)

theorem width_layer (B : FlightBox) (c : Cell) (hb : 0 < β) (hh : 0 ≤ h) :
    c.a+B.l/β ≤ √β*width B c β h := by
  have hp := Real.sqrt_pos.mpr hb
  rw [width,mul_add,mul_div_cancel₀ _ hp.ne']
  exact le_add_of_nonneg_left (by positivity)

theorem width_pad (B : FlightBox) (c : Cell) (hb : 0 < β) (hh : 0 ≤ h) :
    B.l ≤ β*√β*width B c β h := by
  rw [mul_assoc, mul_comm β, ← div_le_iff₀ hb]
  exact (le_add_of_nonneg_left c.layer.le).trans (width_layer B c hb hh)

theorem width_floor (B : FlightBox) (c : Cell) (hb : 1 ≤ β) (hh : 0 ≤ h) :
    B.l ≤ β^2*width B c β h := by
  have hp := zero_lt_one.trans_le hb
  rw [sq]
  exact (width_pad B c hp hh).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨hp.le, by nlinarith⟩) hp.le) (width_pos B c hp hh).le)

theorem width_sqrt (B : FlightBox) (c : Cell) (hb : 1 ≤ β) (hh : 0 ≤ h) :
    √h ≤ (1+1/B.l)*β*width B c β h := by
  have hp := zero_lt_one.trans_le hb
  have hl := B.pad
  have hj : 1/β ≤ 1/B.l*β*width B c β h := by
    field_simp
    linarith only [width_floor B c hb hh]
  have hi := mul_le_mul_of_nonneg_left (width_feed B c hp h) hp.le
  have hr : √h ≤ β*h+1/β := by
    rw [add_comm,← sub_le_iff_le_add,le_div_iff₀ hp]
    nlinarith only [sq_nonneg (β*√h-1),sq_nonneg (β*√h),
      congrArg (β^2 * ·) (sq_sqrt hh)]
  linarith only [hi,hj,hr]

def slope (b e β ω : ℝ) : ℝ := 1+b*e*ω/(2*β)

theorem slope_size (he : |e| = 1) (hw : |ω| ≤ B.Ω) (hh : 0 ≤ h)
    (hb : 1 ≤ β) (hq : 0 < q) (hb' : (2/q)^2 ≤ β)
    (hd : 0 < δ) (hdq : δ ≤ q) (hdw : δ*B.Ω ≤ q*B.l)
    (hs : |b| = δ/width B c β h) :
    |slope b e β ω| ≤ q*√β ∧ |b| *c.a ≤ q*√β := by
  have hp := zero_lt_one.trans_le hb
  have hl := B.pad
  have hv := B.drive
  have hz := width_pos B c hp hh
  have hj : 2 ≤ q*√β := by
    have hu := le_sqrt_of_sq_le hb'
    rwa [div_le_iff₀ hq,mul_comm] at hu
  constructor
  · have hi : |b*e*ω/(2*β)| ≤ q*√β/2 := by
      rw [abs_div,abs_mul,abs_mul,he,mul_one,abs_of_pos (by positivity : 0 < 2*β),hs]
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw
        (by positivity : 0 ≤ δ/width B c β h)) (by positivity : 0 ≤ 2*β)).trans ?_
      field_simp
      linarith only [hdw,mul_le_mul_of_nonneg_left (width_pad B c hp hh) hq.le]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    linarith only [hi,hj]
  have hi := (le_add_of_nonneg_right (by positivity : 0 ≤ B.l/β)).trans
    (width_layer B c hp hh)
  rw [hs,div_mul_eq_mul_div,div_le_iff₀ hz,mul_assoc]
  exact mul_le_mul hdq hi c.layer.le hq.le

end Fusion.Geometry.Beam
