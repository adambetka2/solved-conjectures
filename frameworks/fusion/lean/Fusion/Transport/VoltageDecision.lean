module

public import Fusion.Transport.VoltageBounds

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island

variable {S : Cell} {F G : Flux S} {k θ ω ν ζ : ℝ} {v w : Flow S}

theorem Flux.quiet_contrast (ha : Island.admissible S k θ) (hr : S.reversalRange k θ)
    (hk : k*S.R ≤ 1/50) (hF : F.movingSteady k θ v) (hG : G.movingSteady k θ w)
    (hv : Island.transverse v ζ) (hw : Island.transverse w ζ)
    (hz : ζ*S.R^2 ≤ S.a^2/10000) : |F.contrast G| < 3*S.R^2/4000 := by
  have hp := S.span
  have hl := S.layer
  have hn := hv.1
  have ht := ha.1
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk 2) (sq_nonneg S.a)
  have hc : 9*S.a^2/10 ≤ spreadRate S k ζ := by
    rw [spreadRate,curvature,hr.1]
    linarith only [hz,he,sq_pos_of_pos hl]
  have hm := F.spread_cap ha hF hG hv hw (lt_of_lt_of_le (by positivity) hc)
  have hu := hm.1.trans hm.2
  have hs : 0 ≤ S.labelSquare k := by
    unfold Cell.labelSquare Geometry.bentInput
    exact S.incident_nonneg fun _ => sq_nonneg _
  have hx : (S.R*S.Q)^2-S.labelSquare k ≤ S.R^4 := by
    rw [hr.1]
    linarith only [hs]
  have hy : (ζ+2*(k^2*S.a^2))*S.R^2 ≤ S.a^2/1000 := by
    linarith only [he,hz,sq_pos_of_pos hl]
  have hb := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ ζ+2*(k^2*S.a^2))
  by_contra! h
  have hh := mul_le_mul hc h (by positivity) (le_trans (by positivity) hc)
  linarith only [hu,hb,hh,mul_le_mul_of_nonneg_right hy (sq_nonneg S.R),
    show 0 < S.a^2*S.R^2 by positivity]

theorem Cell.voltage_capacity (hr : S.reversalRange k θ) (ho : 1/8 ≤ ω) :
    capacity S (2*ω) ≤ 145*ω*S.R^6 := by
  have hu := pow_le_pow_left₀ S.layer.le hr.2.2.2.1 2
  have he : 17+4*(2*ω)+15/10000 ≤ 145*ω := by linarith only [ho]
  simp only [capacity,hr.1,max_self]
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ S.R^6),
    mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ S.R^4)]

theorem voltage_decision : VoltageDecisionTarget := by
  intro S k θ v w F G d ha hr hk hF hG hd
  constructor
  · intro ζ hv hw hz
    have hu := F.quiet_contrast ha hr hk hF hG hv hw hz
    linarith only [(abs_le.mp hd.2).2,hu,le_abs_self (F.contrast G)]
  intro ω η ho ht hv hw hp hm
  have hR := S.span
  have hw' : 0 < ω := lt_of_lt_of_le (by norm_num) ho
  have he := mul_le_mul_of_nonneg_left (Cell.reversal_gain ha hr) hw'.le
  have hα := Cell.reversal_alpha ha hr
  have hg : 4*(k^2*S.a^2) ≤ ω*S.minimumGain k θ-η := by
    linarith only [ho,he,ht,hα]
  have hf := F.projected_floor ha hF hG hw'.le hv hw hp hm hg
  have h₁ : 719/1000*ω ≤ ω*S.minimumGain k θ-η-2*(k^2*S.a^2) := by
    linarith only [ho,he,ht,hα]
  have hl := mul_le_mul h₁ (Cell.reversal_mean hr) (by positivity)
    (le_trans (by positivity) h₁)
  have hc := Cell.voltage_capacity hr ho
  by_contra! h
  have hq : F.contrast G ≤ 15*S.R^2/4000 := by linarith only [(abs_le.mp hd.2).1,h]
  have hu := mul_le_mul hq hc (capacity_positive S hp.1).le (by positivity)
  linarith only [hl,hf,hu,show 0 < ω*S.R^8 by positivity]

end Fusion.Transport
