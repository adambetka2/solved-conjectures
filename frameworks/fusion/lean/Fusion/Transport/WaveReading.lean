module

public import Fusion.Transport.WaveBalance

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry

variable {B : FlightBox} {S : Cell} {F : Flux S} {k θ q r b p t β ω M : ℝ} {w z : ℝ × ℝ}

variable {U V : Bundle} {C e : ℝ} {d : Flight.DriveRange} {v : Flow S}

variable {A H : ℝ}

def rapid (B : FlightBox) (M A : ℝ) :=
  ∀ (S : Cell) (F : Flux S) (k θ : ℝ) (d : Flight.DriveRange) (v : Flow S) (p t : ℝ),
    Active B F k θ d v → d.e = 1 → 1 ≤ d.β → S.a^2*p^2 ≤ M*d.β → |p*d.ω| ≤ M*d.β →
      d.β*|F.wave p t-prediction S k θ d.β d.ω p t| ≤ A*burden d p

theorem rapid_cap (B : FlightBox) (hm : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧ rapid B M A := by
  obtain ⟨C,hC,hc⟩ := price_cap B M
  obtain ⟨H,hH,hh⟩ := rough_exposure B
  have hp := rate_pos B hm C
  have hu := cap_pos B
  refine ⟨(1+2*C)*H+rateCap B M C*(streamCap B+H),by positivity,?_⟩
  intro S F k θ d v p t a hs hb ha hr
  have he := difference a hs hm hC hc hb ha hr t
  obtain ⟨_,h₁,h₂⟩ := hh S F k θ d v a.box a.valid a.drive a.fits a.steady a.slack a.fast
  have hz : 1+d.ζ ≤ burden d p := by
    unfold burden
    linarith only [a.valid.2.2.1,mul_nonneg (abs_nonneg p) a.valid.2.2.2]
  have hw := mul_le_mul_of_nonneg_left hz hH.le
  have hw' := mul_le_mul_of_nonneg_left a.weighted (burden_pos a.valid p).le
  refine (mul_le_mul_of_nonneg_left he a.positive.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (h₂.trans hw) (by positivity : 0 ≤ 1+2*C),
    mul_le_mul_of_nonneg_left (add_le_add hw' (h₁.trans hw)) hp.le]

def incidentSine (S : Cell) (k p t : ℝ) :=
  bentInput S k (fun x y => carried (sine p t) (x,y))

theorem small_frequency (a : Active B F k θ d v) (hp : |p| ≤ 1) (t : ℝ) :
    d.β*|F.wave p t-incidentSine S k p t| ≤ slowCap B*streamCap B*(1+|p| *d.ζ) := by
  have hr := raw_bound a.box a.valid a.fits p t
  have he : ‖∫ z, moving k θ v (carried (sine p t)) z ∂(F.heat : Measure (Rect S))‖ ≤
      ∫ z, rawPrice S.a k p d*(z.1.val^2+z.2.val^2) ∂(F.heat : Measure (Rect S)) :=
    norm_integral_le_of_norm_le (F.weighted_integrable.const_mul _)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hr z)
  rw [Real.norm_eq_abs,integral_const_mul] at he
  change _ ≤ rawPrice S.a k p d*F.weighted at he
  change d.β*|F.output (carried (sine p t))-incidentSine S k p t| ≤ _
  rw [(a.steady _ (carried_smooth (sine_smooth p t))).2,incidentSine,add_sub_cancel_left]
  refine (mul_le_mul_of_nonneg_left he a.positive.le).trans ?_
  have hi := a.valid.2.2.2
  have hw := B.drive
  have h₀ : 0 ≤ F.weighted := integral_nonneg (fun _ => by positivity)
  rw [mul_left_comm,mul_right_comm (slowCap B)]
  exact mul_le_mul (slow_bound a.box a.valid a.drive hp) a.weighted
    (mul_nonneg a.positive.le h₀) (by unfold slowCap; positivity)

end Wave

end Fusion.Transport
