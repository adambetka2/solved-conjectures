module

public import Fusion.Transport.WaveOutlet
public import Fusion.Transport.RoughExposure

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry

variable {B : FlightBox} {S : Cell} {F : Flux S} {k θ q r b p t β ω M : ℝ} {w z : ℝ × ℝ}

variable {U V : Bundle} {C e : ℝ} {d : Flight.DriveRange} {v : Flow S}

def covers (B : FlightBox) (M C : ℝ) :=
  ∀ z ∈ allowed B M,
    price B (first B) (second B) z ≤ C ∧ price B (second B) (first B) z ≤ C

theorem covers.fits (hc : covers B M C) (hb : B.contains S k θ)
    (hu : 1 ≤ β) (ha : S.a^2*p^2 ≤ M*β) (hr : |p*ω| ≤ M*β) :
    budgeted B (S.a^2*p^2/β) (p*ω/β) (S.a^2*p/β) k θ C := by
  have hp := tuned S.a ω p (zero_lt_one.trans_le hu)
  obtain ⟨hl,hm,hn⟩ := hp.limits (pow_le_pow_left₀ S.layer.le hb.2.2.1 2) hu ha hr
  intro x y hx hy
  exact hc _ ⟨⟨hl,abs_le.mp hm,abs_le.mp hn⟩,
    Flight.domain_mem hb (hx.trans_eq hb.1.symm) (hy.trans_eq hb.2.1.symm)⟩

def rateCap (B : FlightBox) (M C : ℝ) := max (rawCap B M) (envelopeCap B C)

theorem rate_pos (B : FlightBox) (hm : 0 ≤ M) (C : ℝ) : 0 < rateCap B M C := by
  unfold rateCap rawCap
  positivity

theorem flux_rate (a : Active B F k θ d v) (hs : d.e = 1) (hm : 0 ≤ M)
    (hC : 0 < C) (hc : covers B M C) (hu : 1 ≤ d.β)
    (ha : S.a^2*p^2 ≤ M*d.β) (hr : |p*d.ω| ≤ M*d.β) (t : ℝ) (z : Rect S) :
    |moving k θ v (response B (S.a^2*p^2/d.β) (p*d.ω/d.β) (S.a^2*p/d.β) k θ p t) z| ≤
      rateCap B M C*expense d p B.l z := by
  have h := tuned S.a d.ω p a.positive
  have he := expense_nonneg a.valid p B.l z
  rcases lt_or_ge (z.1.val*z.2.val) (B.l^2/4) with hz|hz
  · exact (near_rate a.box h a.valid a.fits hu hm ha hr t z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
  exact (far_rate a.box h a.drive a.valid a.fits hs hC (hc.fits a.box hu ha hr) t z hz).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) he)

theorem difference (a : Active B F k θ d v) (hs : d.e = 1) (hm : 0 ≤ M)
    (hC : 0 < C) (hc : covers B M C) (hu : 1 ≤ d.β)
    (ha : S.a^2*p^2 ≤ M*d.β) (hr : |p*d.ω| ≤ M*d.β) (t : ℝ) :
    |F.wave p t-prediction S k θ d.β d.ω p t| ≤ (1+2*C)*(1-F.leader d.e) +
      rateCap B M C*(burden d p*F.weighted + d.β*F.lowHeat B.l) := by
  let u := response B (S.a^2*p^2/d.β) (p*d.ω/d.β) (S.a^2*p/d.β) k θ p t
  have h₁ := F.weighted_integrable.const_mul (burden d p)
  have h₂ := (Flight.small_int B.l F).const_mul d.β
  have he : Integrable (expense (S := S) d p B.l) (F.heat : Measure (Rect S)) := h₁.add h₂
  have hh : ‖∫ z, moving k θ v u z ∂(F.heat : Measure (Rect S))‖ ≤
      ∫ z, rateCap B M C*expense d p B.l z ∂(F.heat : Measure (Rect S)) :=
    norm_integral_le_of_norm_le (he.const_mul _)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact flux_rate a hs hm hC hc hu ha hr t z)
  rw [Real.norm_eq_abs,integral_const_mul] at hh
  unfold expense at hh
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul] at hh
  refine (abs_sub_le _ (F.output u) _).trans (add_le_add ?_ ?_)
  · rw [hs]
    exact outlet a.box a.steady hC (hc.fits a.box hu ha hr) p t
  · unfold u
    rw [(a.steady _ (response_smooth _ _ _ _ _ _ _ _)).2,
      wave_input a.box,add_sub_cancel_left]
    exact hh

end Wave

end Fusion.Transport
