module

public import Fusion.Transport.ReflectedField
public import Fusion.Transport.WaveOutlet

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Dispersion

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {w : Mode} {x y k θ a e β ω p t : ℝ} {z : ℝ × ℝ} {S : Cell} {F : Flux S} {u : Test}

variable {M C : ℝ}

def Covered (B : FlightBox) (M C : ℝ) :=
  ∀ e : ℝ, ∀ z ∈ range (axesBox B e) M, budget (axesBox B e) z ≤ C

theorem cover (B : FlightBox) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ Covered B M C := by
  obtain ⟨A,hA,h⟩ := budget_bound B M
  obtain ⟨D,_,g⟩ := budget_bound (flipBox B) M
  refine ⟨max A D,lt_max_of_lt_left hA,?_⟩
  intro e z
  unfold axesBox
  split
  · exact fun hz => le_max_of_le_left (h z hz)
  · exact fun hz => le_max_of_le_right (g z hz)

def signal (B : FlightBox) (k θ a e β ω p t : ℝ) : Test :=
  response (axesBox B e) (mode k θ a β (e*ω) p) (p*(e*ω)/β) (1/√β) p t ∘ Flight.axes e

theorem signal_smooth (B : FlightBox) (k θ a e β ω p t : ℝ) :
    ContDiff ℝ 2 (signal B k θ a e β ω p t) :=
  (response_smooth _ _ _ _ _ _).comp (axes_smooth e)

structure Tuned (B : FlightBox) (M : ℝ) {S : Cell} (F : Flux S) (k θ e β ω p : ℝ) : Prop where
  box : B.contains S k θ
  field : F.turns k θ e β ω B.Ω
  freq : BandLimit (axesBox B e) M k θ S.a β (e*ω) p

theorem Tuned.beta (h : Tuned B M F k θ e β ω p) : 0 < β := h.freq.beta

theorem Tuned.signal_bound (h : Tuned B M F k θ e β ω p) (hc : Covered B M C)
    (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) (t : ℝ) :
    |signal B k θ S.a e β ω p t (x,y)| ≤ C := by
  obtain ⟨hi,hj⟩ := axes_inside B e (hx.trans_eq h.box.1) (hy.trans_eq h.box.2.1)
  exact (response_le _ _ _ _ _ _ _ _ _).trans (hc e _ (h.freq.station hi hj))

theorem Tuned.input (h : Tuned B M F k θ e β ω p) (t : ℝ) :
    bentInput S k (fun x y => signal B k θ S.a e β ω p t (x,y)) = prediction S k θ e β ω p t := by
  dsimp only [prediction]
  refine Flight.input_congr h.box ?_
  intro x y hx hx' hy hy'
  have hl := B.pad
  have hx'' : |x| ≤ B.R := by rw [abs_of_pos (hl.trans_le hx)]; linarith
  have hy'' : |y| ≤ B.Q := by rw [abs_of_pos (hl.trans_le hy)]; linarith
  have hz : B.l^2/2 ≤ x*y := by
    linarith only [mul_le_mul hx hy hl.le (hl.le.trans hx),sq_pos_of_pos hl]
  obtain ⟨hi,hj⟩ := axes_inside B e hx'' hy''
  have ha := h.freq.admit hi hj
  have hh : (axesBox B e).l^2/2 ≤ (Flight.axes e (x,y)).1*(Flight.axes e (x,y)).2 := by
    rwa [axes_pad,axes_label]
  rw [axes_box h.box]
  exact Admitted.start (x := (Flight.axes e (x,y)).1) (y := (Flight.axes e (x,y)).2) ha hh
    (p*(e*ω)/β) (1/√β) p t

theorem Tuned.prediction_le (h : Tuned B M F k θ e β ω p) (hc : Covered B M C) (t : ℝ) :
    |prediction S k θ e β ω p t| ≤ C := by
  have hi := (signal_smooth B k θ S.a e β ω p t).continuous.comp (S.bent_continuous k)
  have he (x : ℝ) (hx : |x-S.d| ≤ S.w+S.b) :
      |signal B k θ S.a e β ω p t (bentX k x (S.sourceY x),bentY k x (S.sourceY x))| ≤ C := by
    obtain ⟨hl,hr⟩ := h.box.2.2.2.1.2.2.2 x hx
    exact h.signal_bound hc hl hr t
  rw [← h.input,abs_le]
  exact ⟨S.incident_floor hi (fun x hx => (abs_le.mp (he x hx)).1),
    (S.incident_compare hi continuous_const (fun x hx => (abs_le.mp (he x hx)).2)).trans_eq
      (S.incident_const _)⟩

theorem Tuned.face (h : Tuned B M F k θ e β ω p) (t x y : ℝ)
    (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) (hr : |(Flight.axes e (x,y)).1| = Flight.reach S e) :
    signal B k θ S.a e β ω p t (x,y) = sin (p*(x*y-t)) := by
  obtain ⟨_,hq⟩ := axes_inside B e (hx.trans_eq h.box.1) (hy.trans_eq h.box.2.1)
  rw [axes_box h.box] at hr
  unfold signal
  rw [Function.comp_apply,← axes_label e (x,y)]
  exact response_end hr hq _ _ _ _ _

theorem Tuned.outlet (h : Tuned B M F k θ e β ω p) (hc : Covered B M C) (t : ℝ) :
    |F.wave p t-F.output (signal B k θ S.a e β ω p t)| ≤ (1+C)*(1-F.leader e) := by
  let v := signal B k θ S.a e β ω p t
  let f := carried (Wave.sine p t)+(-1:ℝ) • v
  have he : F.output f = F.wave p t-F.output v := by
    unfold f
    rw [F.output_add (carried_smooth (Wave.sine_smooth p t)).continuous
      (cmp_scale (signal_smooth B k θ S.a e β ω p t) (-1)).continuous,F.output_scale]
    change F.wave p t+(-1)*F.output v = _
    ring
  have hs (x y : ℝ) : f (x,y) = sin (p*(x*y-t))-v (x,y) := by
    simp [f,carried,Wave.sine,sub_eq_add_neg]
  have hw (x y : ℝ) (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) : |f (x,y)| ≤ 1+C := by
    rw [hs]
    exact (abs_sub ..).trans (add_le_add (abs_sin_le_one _) (h.signal_bound hc hx hy t))
  have hz (x y : ℝ) (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q)
      (hr : |(Flight.axes e (x,y)).1| = Flight.reach S e) : |f (x,y)| ≤ 0 := by
    rw [hs,show v (x,y) = _ from h.face t x y hx hy hr,sub_self,abs_zero]
  have hr := abs_le.mp (trace_bound F.minus (f := fun y => f (-S.R,y))
    (hw _ · (by rw [abs_neg,abs_of_pos S.span]) ·))
  have hd := abs_le.mp (trace_bound F.low (f := fun x => f (x,-S.Q))
    (fun x hx => hw _ _ hx (by rw [abs_neg,abs_of_pos S.depth])))
  have ht := Flux.moving_total h.field.2.2.2
  rw [Flux.total,Flux.escape] at ht
  change |F.wave p t-F.output v| ≤ _
  rw [← he,Flux.output,abs_le,Flux.leader]
  split
  next ha =>
    have hl := abs_le.mp (trace_bound F.plus (f := fun y => f (S.R,y))
      (fun y hy => hz _ _ (abs_of_pos S.span).le hy (by simp [Flight.axes,Flight.reach,ha,S.span.le])))
    have hi := abs_le.mp (trace_bound F.high (f := fun x => f (x,S.Q))
      (fun x hx => hw _ _ hx (abs_of_pos S.depth).le))
    constructor <;> linarith only [hl,hr,hi,hd,congrArg (fun x => (1+C)*x) ht]
  next ha =>
    have hi := abs_le.mp (trace_bound F.high (f := fun x => f (x,S.Q))
      (fun x hx => hz _ _ hx (abs_of_pos S.depth).le (by simp [Flight.axes,Flight.reach,ha,S.depth.le])))
    have hl := abs_le.mp (trace_bound F.plus (f := fun y => f (S.R,y))
      (fun y hy => hw _ _ (abs_of_pos S.span).le hy))
    constructor <;> linarith only [hl,hr,hi,hd,congrArg (fun x => (1+C)*x) ht]

end Dispersion

end Fusion.Transport
