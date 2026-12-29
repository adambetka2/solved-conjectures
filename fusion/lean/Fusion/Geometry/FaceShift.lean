module

public import Fusion.Geometry.BeamMidpoint
public import Fusion.Geometry.ReceiverRate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Beam

open Set Real Transport Island

open MeasureTheory CellTest Probe

variable {B : FlightBox} {c : Cell} {F G : Flux c}
    {k θ β e ω ω' x y u v p b t h δ C q s m : ℝ}

open Flight

def edge (c : Cell) (e r : ℝ) : ℝ :=
  c.diameterSq-(reach c e)^2+r^2/(reach c e)^2

def leading (c : Cell) (e x y : ℝ) : Prop :=
  if e = 1 then x = c.R else y = c.Q

theorem edge_form (c : Cell) (he : |e| = 1) (x y : ℝ) :
    stream c e (x,y) = edge c e (x*y)+2*receiver c e (x,y) := by
  rw [receiver_form c he]
  simp only [stream,edge,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem edge_exact (he : |e| = 1) (hl : leading c e x y) :
    stream c e (x,y) = edge c e (x*y) := by
  rw [edge_form c he]
  unfold leading at hl
  split at hl
  next h => simp [receiver,reach,axes,h,hl,Flight.potential]
  next h => simp [receiver,reach,axes,h,hl,Flight.potential]

theorem receiver_span (c : Cell) (e : ℝ) (hx : |x| ≤ c.R) (hy : |y| ≤ c.Q) :
    0 ≤ receiver c e (x,y) := by
  have hr := sub_nonneg.mpr (sq_le_sq.mpr (hx.trans (le_abs_self _)))
  have hq := sub_nonneg.mpr (sq_le_sq.mpr (hy.trans (le_abs_self _)))
  by_cases hh : e = 1 <;> simp only [receiver,reach,axes,hh,ite_true,ite_false,Flight.potential,
    Function.comp_apply,Prod.fst_swap,Prod.snd_swap] <;> positivity

theorem edge_range (he : |e| = 1) (hx : |x| ≤ c.R) (hy : |y| ≤ c.Q) :
    0 ≤ edge c e (x*y) ∧ edge c e (x*y) ≤ 2*c.diameterSq := by
  have ht : 0 ≤ c.diameterSq-(reach c e)^2 := by
    unfold Cell.diameterSq reach
    split <;> linarith only [sq_nonneg c.R,sq_nonneg c.Q]
  refine ⟨add_nonneg ht (by positivity),?_⟩
  have hi := (stream_range he hx hy).2
  rw [edge_form c he] at hi
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) (receiver_span _ _ hx hy))).trans hi

theorem receiver_ceiling (he : |e| = 1) (hx : |x| ≤ c.R) (hy : |y| ≤ c.Q) :
    |receiver c e (x,y)| ≤ c.diameterSq := by
  rw [abs_of_nonneg (receiver_span c e hx hy)]
  linarith only [(stream_range he hx hy).2,edge_form c he x y,(edge_range he hx hy).1]

def offset (B : FlightBox) : ℝ := B.Ω*(B.R^2+B.Q^2)

def edgeCost (B : FlightBox) : ℝ := B.Ω*(B.R*B.Q)/(min B.R B.Q)^2

theorem offset_nonneg (B : FlightBox) : 0 ≤ offset B :=
  mul_nonneg B.drive (by positivity)

theorem edgeCost_nonneg (B : FlightBox) : 0 ≤ edgeCost B := by
  have := B.span
  have := B.depth
  have := B.drive
  unfold edgeCost
  positivity

theorem offset_control (hc : B.contains c k θ) (he : |e| = 1) (hw : |ω| ≤ B.Ω)
    (hb : 0 < β) (hu : 0 ≤ u ∧ u ≤ 2*c.diameterSq) (hv : 0 ≤ v ∧ v ≤ 2*c.diameterSq) :
    |e*ω*(u-v)/(2*β)| ≤ offset B/β := by
  have hh : |u-v| ≤ 2*c.diameterSq := abs_le.mpr ⟨by linarith, by linarith⟩
  have hd := mul_le_mul hw hh (abs_nonneg _) B.drive
  rw [Cell.diameterSq,hc.1,hc.2.1] at hd
  rw [abs_div,abs_mul,abs_mul,he,one_mul,abs_of_pos (by positivity : 0 < 2*β),offset]
  exact (div_le_div_of_nonneg_right hd (by positivity : 0 ≤ 2*β)).trans_eq (by ring)

theorem edge_control (hc : B.contains c k θ) (he : |e| = 1) (hw : |ω| ≤ B.Ω)
    (hb : 0 < β) (hx : |x| ≤ c.R*c.Q) (hy : |y| ≤ c.R*c.Q) :
    |e*ω*(edge c e x-edge c e y)/(2*β)| ≤ edgeCost B/β*|x-y| := by
  have hg : min B.R B.Q ≤ reach c e := by
    unfold reach
    rw [hc.1,hc.2.1]
    split
    · exact min_le_left _ _
    exact min_le_right _ _
  have hp := lt_min B.span B.depth
  have hr := reach_pos c e
  have hi := (abs_add_le x y).trans (add_le_add hx hy)
  rw [hc.1,hc.2.1,← two_mul] at hi
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul hw hi (abs_nonneg _) B.drive) (abs_nonneg (x-y))
  unfold edge edgeCost
  rw [add_sub_add_left_eq_sub,← sub_div,sq_sub_sq,abs_div,abs_mul,abs_mul,he,one_mul,
    abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*β),abs_of_nonneg (sq_nonneg (reach c e))]
  rw [← mul_div_assoc,← mul_assoc,← div_mul_eq_div_div]
  exact ((div_le_div_of_nonneg_right ht (by positivity : 0 ≤ reach c e ^ 2 * (2*β))).trans
    (div_le_div_of_nonneg_left (by have := B.drive; have := B.span; have := B.depth; positivity)
      (by positivity : 0 < min B.R B.Q ^ 2 * (2*β))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hg 2) (by positivity)))).trans_eq
        (by field_simp)

theorem focus_identity (c : Cell) (he : |e| = 1) (k β ω x y : ℝ) :
    let Z := shifted c e β ω
    x*y-focus c k e β ω = Z (x,y)-Z (entry c k c.d) -
      e*ω*(stream c e (x,y)-edge c e (sampleLabel c k c.d))/(2*β) := by
  let z := entry c k c.d
  have hh : stream c e z = edge c e (sampleLabel c k c.d)+2*receiver c e z :=
    edge_form c he z.1 z.2
  dsimp only [shifted,focus]
  rw [show stream c e (entry c k c.d) = _ from hh]
  change x*y-(sampleLabel c k c.d+e*ω*receiver c e z/β) =
    x*y+e*ω*stream c e (x,y)/(2*β) -
    (sampleLabel c k c.d+e*ω*(edge c e (sampleLabel c k c.d)+2*receiver c e z)/(2*β)) - _
  ring

theorem focus_span (hc : B.contains c k θ) (he : |e| = 1) (hw : |ω| ≤ B.Ω)
    (hb : 0 < β) (hx : |x| ≤ c.R) (hy : |y| ≤ c.Q) :
    let Z := shifted c e β ω
    |x*y-focus c k e β ω| ≤ |Z (x,y)-Z (entry c k c.d)| + offset B/β := by
  obtain ⟨hl,hr⟩ := hc.2.2.2.1.2.2.2 c.d (at_middle c)
  dsimp only
  rw [focus_identity c he]
  exact (abs_sub _ _).trans (add_le_add le_rfl
    (offset_control hc he hw hb (stream_range he hx hy) (edge_range he hl hr)))

theorem focus_leading (hc : B.contains c k θ) (he : |e| = 1) (hw : |ω| ≤ B.Ω)
    (hb : 0 < β) (hb' : edgeCost B ≤ β) (hx : |x| ≤ c.R) (hy : |y| ≤ c.Q)
    (hl : leading c e x y) :
    let Z := shifted c e β ω
    |x*y-focus c k e β ω| ≤ 2*|Z (x,y)-Z (entry c k c.d)| + edgeCost B*offset B/β^2 := by
  intro Z
  obtain ⟨hu,hv⟩ := hc.2.2.2.1.2.2.2 c.d (at_middle c)
  have hi := offset_control hc he hw hb (stream_range he hx hy) (stream_range he hu hv)
  have hj : |x*y-sampleLabel c k c.d| ≤ |Z (x,y)-Z (entry c k c.d)|+offset B/β := by
    refine le_trans (b := |Z (x,y)-Z (entry c k c.d) -
      e*ω*(stream c e (x,y)-stream c e (entry c k c.d))/(2*β)|) ?_
      ((abs_sub _ _).trans (add_le_add le_rfl hi))
    exact le_of_eq (congrArg abs (by
      change x*y-(entry c k c.d).1*(entry c k c.d).2 = _
      unfold Z shifted
      ring))
  have hg := edge_control hc he hw hb
    ((abs_mul x y).le.trans (mul_le_mul hx hy (abs_nonneg _) c.span.le))
    ((abs_mul _ _).le.trans (mul_le_mul hu hv (abs_nonneg _) c.span.le))
  rw [focus_identity c he,edge_exact he hl]
  refine (abs_sub _ _).trans (add_le_add le_rfl
    (hg.trans (mul_le_mul_of_nonneg_left hj (div_nonneg (edgeCost_nonneg B) hb.le))) |>.trans ?_)
  rw [mul_add]
  have hv' := mul_le_of_le_one_left (abs_nonneg (Z (x,y)-Z (entry c k c.d)))
    ((div_le_one hb).mpr hb')
  linarith only [hv',show edgeCost B/β*(offset B/β) = edgeCost B*offset B/β^2 by ring]

end Fusion.Geometry.Beam
