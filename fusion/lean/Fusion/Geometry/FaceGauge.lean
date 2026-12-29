module

public import Fusion.Geometry.FaceShift
public import Fusion.Geometry.ShiftedRate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Beam

open Set Real Transport Island

open MeasureTheory CellTest Probe

variable {B : FlightBox} {c : Cell} {F G : Flux c}
    {k θ β e ω ω' x y u v p b t h δ C q s m : ℝ}

variable {f g : Test}

theorem face_gauge (F : Flux c) (ht : F.total = 1) (e C : ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (ha : ∀ x y, |x| ≤ c.R → |y| ≤ c.Q → f (x,y) ≤ g (x,y)+C)
    (hm : ∀ x y, |x| ≤ c.R → |y| ≤ c.Q → leading c e x y → f (x,y) ≤ g (x,y)) :
    F.output f ≤ F.output g + C*(1-F.leader e) := by
  let u := fun z => C + g z
  have hu : Continuous u := continuous_const.add hg
  have hh (x y : ℝ) (hx : |x| ≤ c.R) (hy : |y| ≤ c.Q) : f (x,y) ≤ u (x,y) :=
    (ha x y hx hy).trans_eq (add_comm _ _)
  have hc (x : ℝ) (P : FiniteMeasure (Segment c.Q)) (hx : |x| ≤ c.R) :
      Transport.trace P (fun y => f (x,y)) ≤
      load P*C+Transport.trace P (fun y => g (x,y)) := by
    have hr : Continuous fun y : ℝ => (x,y) := continuous_const.prodMk continuous_id
    rw [← trace_const,← trace_add P continuous_const (show Continuous (fun y => g (x,y)) from hg.comp hr)]
    exact trace_mono P (hf.comp hr) (hu.comp hr) (hh x · hx)
  have hd (y : ℝ) (P : FiniteMeasure (Segment c.R)) (hy : |y| ≤ c.Q) :
      Transport.trace P (fun x => f (x,y)) ≤
      load P*C+Transport.trace P (fun x => g (x,y)) := by
    have hq : Continuous fun x : ℝ => (x,y) := continuous_id.prodMk continuous_const
    rw [← trace_const,← trace_add P continuous_const (show Continuous (fun x => g (x,y)) from hg.comp hq)]
    exact trace_mono P (hf.comp hq) (hu.comp hq) (fun x hx => hh x y hx hy)
  have hr := abs_of_pos c.span
  have hq := abs_of_pos c.depth
  have hn := hc (-c.R) F.minus (by rw [abs_neg,hr])
  have hl := hd (-c.Q) F.low (by rw [abs_neg,hq])
  have hj := congrArg (· * C) ht
  unfold Flux.total Flux.escape at hj
  unfold Flux.output Flux.leader
  split
  next he =>
    have h₁ : Continuous fun y : ℝ => (c.R,y) := continuous_const.prodMk continuous_id
    have h₂ := trace_mono F.plus (hf.comp h₁) (hg.comp h₁)
      (fun y hy => hm c.R y hr.le hy (by simp [leading,he]))
    unfold Function.comp at h₂
    linarith only [hn,hl,h₂,hd c.Q F.high hq.le,hj]
  next he =>
    have h₁ : Continuous fun x : ℝ => (x,c.Q) := continuous_id.prodMk continuous_const
    have h₂ := trace_mono F.high (hf.comp h₁) (hg.comp h₁)
      (fun x hx => hm x c.Q hx hq.le (by simp [leading,he]))
    unfold Function.comp at h₂
    linarith only [hn,hl,h₂,hc c.R F.plus hr.le,hj]

def premium (B : FlightBox) (δ : ℝ) : ℝ := δ*(edgeCost B*offset B)/B.l

def decay (B : FlightBox) : ℝ := plateDecay B.R B.Q B.Θ B.K B.l

def threshold (B : FlightBox) : ℝ := plateThreshold B.R B.Q B.Θ B.Ω B.K B.l

def leakage (B : FlightBox) : ℝ := plateFactor B.R B.Q B.Ω B.K

theorem decay_pos (B : FlightBox) : 0 < decay B ∧ 0 < leakage B ∧ 0 < threshold B := by
  obtain ⟨hl,hm,hu,_⟩ := plate_loss B.R B.Q B.Θ B.Ω B.K B.l B.span B.depth
    B.guide B.drive B.layer B.pad
  exact ⟨hl,hm,hu⟩

theorem leakage_bound (hc : B.contains c k θ) (ht : F.turns k θ e β ω B.Ω)
    (hb : threshold B ≤ β) :
    1-F.leader e ≤ leakage B*exp (-decay B*β) :=
  (plate_loss B.R B.Q B.Θ B.Ω B.K B.l B.span B.depth B.guide B.drive B.layer B.pad).2.2.2
    c F k θ e β ω hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2 ht hb

theorem premium_nonneg (B : FlightBox) (hd : 0 < δ) : 0 ≤ premium B δ :=
  div_nonneg (mul_nonneg hd.le (mul_nonneg (edgeCost_nonneg B) (offset_nonneg B))) B.pad.le

theorem scaled_leading (B : FlightBox) (c : Cell) (hd : 0 < δ)
    (hb : 1 ≤ β) (hh : 0 ≤ h) :
    δ/width B c β h*(edgeCost B*offset B/β^2) ≤ premium B δ := by
  have hp := zero_lt_one.trans_le hb
  have hz := width_pos B c hp hh
  have ht := B.pad
  have hj := mul_nonneg hd.le (mul_nonneg (edgeCost_nonneg B) (offset_nonneg B))
  have hi := div_le_div_of_nonneg_left hj ht (width_floor B c hb hh)
  exact le_trans (le_of_eq (by ring)) hi

theorem scaled_cross (c : Cell) (hb : 1 ≤ β) (hh : 0 ≤ h)
    (hd : δ*offset B ≤ decay B*B.l) :
    δ/width B c β h*(offset B/β) ≤ decay B*β := by
  have hp := zero_lt_one.trans_le hb
  have hz := width_pos B c hp hh
  have hi := hd.trans (mul_le_mul_of_nonneg_left (width_floor B c hb hh) (decay_pos B).1.le)
  field_simp
  linarith only [hi]

theorem gauge_cross (hc : B.contains c k θ) (ht : F.turns k θ e β ω B.Ω)
    (hb : 1 ≤ β) (hh : 0 ≤ h) (hd : 0 < δ) (hw : δ*offset B ≤ decay B*B.l)
    (hx : |x| ≤ c.R) (hy : |y| ≤ c.Q) :
    let Z := shifted c e β ω
    let s := δ/width B c β h
    gauge (δ/2/width B c β h) (focus c k e β ω) (carried id) (x,y) ≤
      exp (premium B δ)*gauge s (Z (entry c k c.d)) Z (x,y)+exp (decay B*β) := by
  intro Z s
  have hp := zero_lt_one.trans_le hb
  have hs : 0 ≤ s := (div_pos hd (width_pos B c hp hh)).le
  have hj := mul_le_mul_of_nonneg_left (focus_span hc ht.1 ht.2.2.1 hp hx hy) hs
  have hi : s*(offset B/β) ≤ decay B*β := scaled_cross c hb hh hw
  change exp (δ/2/width B c β h* |x*y-focus c k e β ω|) ≤
    exp (premium B δ)*exp (s* |Z (x,y)-Z (entry c k c.d)|) + _
  rw [← exp_add,show δ/2/width B c β h = s/2 by unfold s; ring]
  rcases le_total (decay B*β) (s* |Z (x,y)-Z (entry c k c.d)|) with hl | hl
  · refine (exp_le_exp.mpr ?_).trans (le_add_of_nonneg_right (exp_pos _).le)
    linarith only [hi,hj,hl,premium_nonneg B hd]
  refine (exp_le_exp.mpr ?_).trans (le_add_of_nonneg_left (exp_pos _).le)
  linarith only [hi,hj,hl]

theorem gauge_leading (hc : B.contains c k θ) (ht : F.turns k θ e β ω B.Ω)
    (hb : 1 ≤ β) (hh : 0 ≤ h) (hd : 0 < δ) (hg : edgeCost B ≤ β)
    (hx : |x| ≤ c.R) (hy : |y| ≤ c.Q) (hl : leading c e x y) :
    let Z := shifted c e β ω
    let s := δ/width B c β h
    gauge (δ/2/width B c β h) (focus c k e β ω) (carried id) (x,y) ≤
      exp (premium B δ)*gauge s (Z (entry c k c.d)) Z (x,y) := by
  intro Z s
  have hp := zero_lt_one.trans_le hb
  have hs : 0 ≤ s := (div_pos hd (width_pos B c hp hh)).le
  have hj := mul_le_mul_of_nonneg_left (focus_leading hc ht.1 ht.2.2.1 hp hg hx hy hl) hs
  have hi : s*(edgeCost B*offset B/β^2) ≤ premium B δ := scaled_leading B c hd hb hh
  change exp (δ/2/width B c β h* |x*y-focus c k e β ω|) ≤
    exp (premium B δ)*exp (s* |Z (x,y)-Z (entry c k c.d)|)
  rw [← exp_add,show δ/2/width B c β h = s/2 by unfold s; ring]
  exact exp_le_exp.mpr (by linarith only [hi,hj,premium_nonneg B hd])

end Fusion.Geometry.Beam
