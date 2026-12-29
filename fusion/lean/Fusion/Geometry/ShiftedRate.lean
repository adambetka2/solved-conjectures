module

public import Fusion.Geometry.ShiftedInput
public import Fusion.Geometry.TiltBudget
public import Fusion.Transport.TiltGate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Beam

open Set Real Transport Island

open MeasureTheory CellTest Probe

variable {B : FlightBox} {c : Cell} {F G : Flux c}
    {k θ β e ω ω' x y u v p b t h δ C q s m : ℝ}

theorem tilt_cancel (he : |e| = 1) (hb : 0 < β) (k θ ω b t : ℝ) (z : Rect c) :
    let p := slope b e β ω
    moving k θ (swirl c k θ e β ω) (tiltField c e p b t) z =
      -(b*(2*k^2*c.a^2*(z.1.val+z.2.val)^2)) - p*(e*streamRate c k θ z.1 z.2)
      - 2*β*Island.gain k θ z.1 z.2*(z.1.val^2+z.2.val^2) := by
  dsimp only
  rw [tilt_run,stream_run _ _ _ _ he,current,← across,swirl_across]
  unfold slope
  field_simp
  ring

structure Estimate (B : FlightBox) (q δ β : ℝ) : Prop where
  positive : 0 < q
  upper : q ≤ 1
  cost : q*tariff B ≤ gainFloor B.R B.Q B.Θ
  strict : 0 < δ
  small : δ ≤ q
  reach : δ*B.Ω ≤ q*B.l
  unit : 1 ≤ β
  high : (2/q)^2 ≤ β

theorem shift_rate (ha : Estimate B q δ β) (hc : B.contains c k θ)
    (he : |e| = 1) (hw : |ω| ≤ B.Ω) (hh : 0 ≤ h) (hs : |b| = δ/width B c β h)
    (t : ℝ) (z : Rect c) :
    moving k θ (swirl c k θ e β ω)
      (fun z => exp (tiltField c e (slope b e β ω) b t z)) z ≤ 0 := by
  have hb := zero_lt_one.trans_le ha.unit
  obtain ⟨hl,hu⟩ := slope_size he hw hh ha.unit ha.positive ha.high ha.strict ha.small ha.reach hs
  have ht := tilt_bill hc he ha.unit ha.upper hu hl t z
  have hg := gain_floor hc.2.2.2.1 hc.2.2.2.2.1 z
  rw [show gainFloor c.R c.Q B.Θ = gainFloor B.R B.Q B.Θ by rw [hc.1,hc.2.1]] at hg
  have hj : q*tariff B ≤ 2*Island.gain k θ z.1 z.2 := by
    linarith only [ha.cost,hg,gain_floor_pos B.R B.Q B.guide]
  rw [moving_profile k θ _ (tilt_smooth _ _ _ _ _) contDiff_exp,
    Real.deriv_exp,Real.deriv_exp,← mul_add,tilt_cancel he hb]
  apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
  linarith only [ht,mul_le_mul_of_nonneg_right hj
    (by positivity : 0 ≤ β*(z.1.val^2+z.2.val^2))]

theorem shift_output (ha : Estimate B q δ β) (hc : B.contains c k θ)
    (ht : F.turns k θ e β ω B.Ω) (hh : 0 ≤ h) (hf : feed c k t h)
    (hs : |b| = δ/width B c β h) :
    let m₀ := shifted c e β ω (entry c k c.d)
    F.output (fun z => exp (tiltField c e (slope b e β ω) b (b*m₀) z)) ≤ budget B δ := by
  intro m₀
  obtain ⟨_,he⟩ := ht.2.2.2 _ (tilt_smooth c e (slope b e β ω) b (b*m₀)).exp
  rw [he]
  refine (add_le_of_nonpos_right ?_).trans (input_bound hc ht.1 ht.2.2.1 ha.unit hh hf hs)
  exact integral_nonpos (shift_rate ha hc ht.1 ht.2.2.1 hh hs (b*m₀))

theorem shifted_continuous (c : Cell) (e β ω : ℝ) : Continuous (shifted c e β ω) :=
  (continuous_fst.mul continuous_snd).add
    ((continuous_const.mul (stream_regular c e).continuous).div_const _)

theorem gauge_continuous {Z : Test} (hZ : Continuous Z) (s m : ℝ) :
    Continuous (gauge s m Z) := by
  exact (continuous_const.mul (hZ.sub continuous_const).abs).rexp

theorem shift_moment (ha : Estimate B q δ β) (hc : B.contains c k θ)
    (ht : F.turns k θ e β ω B.Ω) (hh : 0 ≤ h) (hf : feed c k t h) :
    let Z := shifted c e β ω
    F.output (gauge (δ/width B c β h) (Z (entry c k c.d)) Z) ≤ 2*budget B δ := by
  intro Z
  let s := δ/width B c β h
  let m₀ := Z (entry c k c.d)
  let f (b : ℝ) : Test := fun z => exp (tiltField c e (slope b e β ω) b (b*m₀) z)
  have hs : 0 ≤ s := (div_pos ha.strict (width_pos B c (zero_lt_one.trans_le ha.unit) hh)).le
  have hc' (b : ℝ) : Continuous (f b) := (tilt_smooth _ _ _ _ _).exp.continuous
  refine (F.output_compare (gauge_continuous (shifted_continuous c e β ω) s m₀)
    ((hc' s).add (hc' (-s))) ?_).trans ?_
  · intro x y hx hy
    have hu := (stream_range ht.1 hx hy).1
    simp only [Pi.add_apply, f, shift_tilt, gauge]
    rcases le_total 0 (shifted c e β ω (x,y)-m₀) with hz|hz
    · rw [abs_of_nonneg hz]
      exact (exp_le_exp.mpr (le_add_of_nonneg_right hu)).trans (le_add_of_nonneg_right (exp_pos _).le)
    rw [abs_of_nonpos hz,mul_neg,← neg_mul]
    exact (exp_le_exp.mpr (le_add_of_nonneg_right hu)).trans (le_add_of_nonneg_left (exp_pos _).le)
  rw [F.output_add (hc' _) (hc' _),two_mul]
  exact add_le_add (shift_output ha hc ht hh hf (abs_of_nonneg hs))
    (shift_output ha hc ht hh hf ((abs_neg s).trans (abs_of_nonneg hs)))

end Fusion.Geometry.Beam
