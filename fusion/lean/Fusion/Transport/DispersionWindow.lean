module

public import Fusion.Transport.DispersionChart

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Dispersion

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {w : Mode} {x y k θ a e β ω p t : ℝ} {z : ℝ × ℝ} {S : Cell} {F : Flux S} {u : Test}

def restrict (B : FlightBox) (u : Test) : Test := fun z => Flight.window B z.1 z.2 * u z

def damping (B : FlightBox) : Profile := fun w => restrict B (action B w)

def delay (B : FlightBox) : Profile := fun w => restrict B (shift B w)

def duration (B : FlightBox) : Test := restrict B (Flight.potential B.R)

def phase (B : FlightBox) (w : Mode) (r b p t : ℝ) : Test := fun z =>
  p*(z.1*z.2-t)+r*duration B z+b*delay B w z

def response (B : FlightBox) (w : Mode) (r b p t : ℝ) : Test := fun z =>
  exp (-damping B w z) * sin (phase B w r b p t z)

theorem smoothAt.restrict {P : Profile} (hp : smoothAt 2 P) (B : FlightBox) :
    smoothAt 2 (fun w => Dispersion.restrict B (P w)) :=
  ((Flight.window_smooth B).comp contDiff_snd).mul hp

theorem damping_smooth (B : FlightBox) : smoothAt 2 (damping B) :=
  (action_smooth B).lower.restrict B

theorem delay_smooth (B : FlightBox) : smoothAt 2 (delay B) :=
  (shift_smooth B).restrict B

theorem duration_smooth (B : FlightBox) : ContDiff ℝ 2 (duration B) :=
  (Flight.window_smooth B).mul (show ContDiff ℝ 2 (Flight.potential B.R) by
    unfold Flight.potential
    fun_prop)

theorem phase_smooth (B : FlightBox) (w : Mode) (r b p t : ℝ) :
    ContDiff ℝ 2 (phase B w r b p t) :=
  ((contDiff_const.mul ((contDiff_fst.mul contDiff_snd).sub contDiff_const)).add
    (contDiff_const.mul (duration_smooth B))).add
      (contDiff_const.mul ((delay_smooth B).slice w))

theorem response_smooth (B : FlightBox) (w : Mode) (r b p t : ℝ) :
    ContDiff ℝ 2 (response B w r b p t) :=
  ((damping_smooth B).slice w).neg.exp.mul (phase_smooth B w r b p t).sin

theorem restrict_eq (hu : Test) (hz : B.l^2/2 ≤ z.1*z.2) : restrict B hu z = hu z := by
  rw [restrict,Flight.window_open hz,one_mul]

theorem restrict_near (hu : Test) (hz : B.l^2/2 < z.1*z.2) :
    restrict B hu =ᶠ[𝓝 z] hu := by
  have hc : Continuous (fun z : ℝ × ℝ => z.1*z.2) := continuous_fst.mul continuous_snd
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hz)] with v h
  exact restrict_eq hu (le_of_lt h)

theorem Admitted.start (h : Admitted B w (x,y)) (hz : B.l^2/2 ≤ x*y) (r b p t : ℝ) :
    response B w r b p t (x,y) = mark B.R w r b p t (x,y) := by
  have h₀ : B.l^2/2 ≤ (x,y).1*(x,y).2 := hz
  rw [response,damping,phase,duration,Dispersion.delay,restrict_eq _ h₀,restrict_eq _ h₀,restrict_eq _ h₀,
    (h.active hz).eq_of_nhds,h.delay hz]
  rfl

theorem restrict_travel (hy : |y| ≤ B.Q) (u : Test) :
    restrict B (travel B u) (x,y) = Flight.primitive B u (x,y) := by
  rcases le_total (x*y) (B.l^2/4) with h|h
  · simp only [restrict,Flight.primitive,Flight.window_shut h,zero_mul]
  have hx : Wave.entrance B ≤ |x| := by
    rw [Wave.entrance,div_le_iff₀ (mul_pos (by norm_num) B.depth)]
    have hi : x*y ≤ |x| * B.Q :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    linarith
  rw [restrict,travel,Wave.horizon_eq hx,Flight.primitive,(Flight.terminal_near hy h).2.eq_of_nhds]

theorem response_end (hx : |x| = B.R) (hy : |y| ≤ B.Q) (w : Mode) (r b p t : ℝ) :
    response B w r b p t (x,y) = sin (p*(x*y-t)) := by
  have ht := congrArg (fun z : ℝ => z^2) hx
  simp only [sq_abs] at ht
  simp only [response,phase,damping,delay,action,shift,restrict_travel hy,Flight.primitive_end hx hy]
  simp [duration,restrict,Flight.potential,ht]

theorem travel_rate (hu : ContDiff ℝ 2 u) (hy : |y| ≤ B.Q) (hz : B.l^2/2 < x*y) :
    Wave.run (restrict B (travel B u)) (x,y) = -u (x,y) := by
  have hc : Continuous (fun z : ℝ × ℝ => |z.1|) := continuous_fst.abs
  have he : restrict B (travel B u) =ᶠ[𝓝 (x,y)] Flight.primitive B u := by
    filter_upwards [(hc.continuousAt (x := (x,y))).eventually
      (lt_mem_nhds (Wave.entrance_lt hy hz.le)),
      (Flight.terminal_near hy (by linarith [sq_nonneg B.l] : B.l^2/4 ≤ x*y)).2.comp_tendsto
        (continuous_fst.continuousAt (x := (x,y))).tendsto] with v hv hg
    change Flight.terminal B v.1 = log B.R-log v.1 at hg
    rw [restrict,travel,Wave.horizon_eq (le_of_lt hv),Flight.primitive,hg]
  rw [Wave.run,he.fderiv_eq,Flight.orbit_slope (Flight.primitive_test B hu),Flight.displaced hu hy,
    Flight.window_open hz.le,neg_one_mul]

end Dispersion

end Fusion.Transport
