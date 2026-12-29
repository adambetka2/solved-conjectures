module

public import Fusion.Transport.OrientedSignal
public import Fusion.Transport.WaveOrigin

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Dispersion

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {w : Mode} {x y k θ a e β ω p t : ℝ} {z : ℝ × ℝ} {S : Cell} {F : Flux S} {u : Test}

variable {M C : ℝ}

theorem near_sine (B : FlightBox) (k θ a e β ω p t : ℝ) (hz : z.1*z.2 ≤ B.l^2/4) :
    signal B k θ a e β ω p t z = carried (Wave.sine p t) z := by
  have hh : (Flight.axes e z).1*(Flight.axes e z).2 ≤ (axesBox B e).l^2/4 := by
    rwa [axes_label,axes_pad]
  simp only [signal,Function.comp_apply,response,phase,damping,duration,delay,restrict,
    Flight.window_shut hh,zero_mul,neg_zero,exp_zero,one_mul,mul_zero,add_zero,axes_label,
    carried,Wave.sine]

def bareCost (B : FlightBox) (M : ℝ) := √M+4*Wave.curveLimit B^2*(B.K*√M)+M

theorem Tuned.bare (h : Tuned B M F k θ e β ω p) (t : ℝ) (z : Rect S)
    (hz : z.1.val*z.2.val < B.l^2/4) :
    |moving k θ (swirl S k θ e β ω) (signal B k θ S.a e β ω p t) z| ≤
      β^2*bareCost B M*(z.1.val^2+z.2.val^2) := by
  let d : Flight.DriveRange := ⟨e,β,ω,0,0⟩
  have hd : d.valid := ⟨h.field.1,h.beta.le,le_rfl,le_rfl⟩
  have h₀ : signal B k θ S.a e β ω p t =ᶠ[𝓝 (point z)] carried (Wave.sine p t) := by
    have hc : Continuous (fun x : ℝ × ℝ => x.1*x.2) := continuous_fst.mul continuous_snd
    have hh : (point z).1*(point z).2 < B.l^2/4 := hz
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hh)] with x he
    exact near_sine _ _ _ _ _ _ _ _ _ (le_of_lt he)
  rw [Wave.moving_germ h.box.2.2.2.1 (signal_smooth _ _ _ _ _ _ _ _ _)
    (carried_smooth (Wave.sine_smooth p t)) _ _ h₀]
  refine (Wave.raw_bound h.box hd (hd.nominal S k θ) p t z).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hs := sqrt_pos_of_pos h.beta
  have h₁ : √β ≤ β := by nlinarith only [sq_sqrt h.beta.le,one_le_sqrt.mpr h.freq.fast]
  have h₂ := pow_le_pow_right₀ h.freq.fast (show 1 ≤ (2:ℕ) by decide)
  rw [pow_one] at h₂
  have ha := h.freq.angular
  rw [abs_div,abs_of_pos (mul_pos h.beta hs),div_le_iff₀ (mul_pos h.beta hs),
    mul_left_comm p e ω,abs_mul,h.field.1,one_mul] at ha
  have hx := ha.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ h.beta.le)
    (sqrt_nonneg M))
  have hb := h.freq.transverse
  rw [abs_div,abs_of_pos hs,div_le_iff₀ hs] at hb
  have hv : |S.a^2*p| ≤ B.K*(√M*β^2) := by
    rw [sq,mul_assoc,abs_mul,abs_of_pos S.layer]
    exact mul_le_mul h.box.2.2.1
      (hb.trans (mul_le_mul_of_nonneg_left (h₁.trans h₂) (sqrt_nonneg _))) (abs_nonneg _) B.layer.le
  have hw := h.freq.width.trans (mul_le_mul_of_nonneg_left h₂ h.freq.positive)
  have ht := mul_le_mul (Wave.curve_limit h.box) hv (abs_nonneg _) (sq_nonneg _)
  dsimp only [Wave.rawPrice,d,bareCost]
  linarith only [hx,ht,hw]

theorem Tuned.rate (h : Tuned B M F k θ e β ω p) (hc : Covered B M C) (t : ℝ) (z : Rect S) :
    let j := moving k θ (swirl S k θ e β ω) (signal B k θ S.a e β ω p t) z
    |j| ≤ β^2*C ∧ (B.l^2/2 < z.1.val*z.2.val → |j| ≤ C) := by
  let w := mode k θ S.a β (e*ω) p
  let D := axesBox B e
  let v := Flight.axes e (point z)
  have he := axes_inside B e ((abs_le.mpr z.1.property).trans_eq h.box.1)
    ((abs_le.mpr z.2.property).trans_eq h.box.2.1)
  have hi : |v.1| ≤ D.R := he.1
  have hj : |v.2| ≤ D.Q := he.2
  have ha := h.freq.admit hi hj
  have hu := hc e _ (h.freq.station hi hj)
  have hr := moving_rate (response_smooth D w (p*(e*ω)/β) (1/√β) p t) h.field.1 z ha β ω
  have hs := mode_scaled k θ S.a (e*ω) p h.beta
  intro j
  have hx : j = Dispersion.rate w S.a β (e*ω) (response D w (p*(e*ω)/β) (1/√β) p t) v := hr
  rw [hx]
  constructor
  · have hl := global_rate hs (one_le_sqrt.mpr h.freq.fast) D t v
    rw [show (√β)^4 = β^2 by rw [show 4 = 2*2 by decide,pow_mul,sq_sqrt h.beta.le],
      sq_sqrt h.beta.le] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg β))
  intro hz
  have ht : D.l^2/2 < v.1*v.2 := by rw [show D.l = B.l from axes_pad _ _,show v.1*v.2 = _ from axes_label e _]; exact hz
  have hl := active_rate (x := v.1) (y := v.2) hs ha ht t
  rw [sq_sqrt h.beta.le] at hl
  exact hl.trans hu

def fee (B : FlightBox) (M C : ℝ) := max (bareCost B M) (2*C/B.l^2)

theorem fee_pos (B : FlightBox) (M : ℝ) (hC : 0 < C) : 0 < fee B M C :=
  lt_max_of_lt_right (div_pos (mul_pos (by norm_num) hC) (sq_pos_of_pos B.pad))

theorem Tuned.local_rate (h : Tuned B M F k θ e β ω p) (hC : 0 < C) (hc : Covered B M C)
    (t : ℝ) (z : Rect S) :
    |moving k θ (swirl S k θ e β ω) (signal B k θ S.a e β ω p t) z| ≤
      fee B M C*((z.1.val^2+z.2.val^2)+β^2*Flight.small B.l z) := by
  have ht := fee_pos B M hC
  have hs : 0 ≤ fee B M C*(z.1.val^2+z.2.val^2) := by positivity
  obtain ⟨hl,hh⟩ := h.rate hc t z
  rw [Flight.small,mul_add]
  rcases lt_or_ge (z.1.val*z.2.val) (B.l^2/4) with hz|hz
  · rw [ite_eq_left (by linarith only [hz,sq_nonneg B.l])]
    refine (h.bare t z hz).trans (le_add_of_nonneg_of_le hs ?_)
    rw [mul_comm (β^2),mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hp := (div_le_iff₀ (sq_pos_of_pos B.pad)).mp
    (show 2*C/B.l^2 ≤ fee B M C from le_max_right _ _)
  have hq : C ≤ fee B M C*(z.1.val^2+z.2.val^2) := by
    have hu : B.l^2 ≤ 2*(z.1.val^2+z.2.val^2) := by
      nlinarith only [hz,sq_nonneg (z.1.val-z.2.val)]
    linarith only [hp,mul_le_mul_of_nonneg_left hu ht.le]
  split
  next =>
    exact hl.trans (le_add_of_nonneg_of_le hs (by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hq (sq_nonneg _)))
  next he =>
    rw [mul_zero,mul_zero,add_zero]
    exact (hh (lt_of_not_ge he)).trans hq

end Dispersion

end Fusion.Transport
