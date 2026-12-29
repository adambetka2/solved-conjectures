module

public import Fusion.Geometry.Gap
public import Fusion.Geometry.Rates
public import Fusion.Transport.AxisSource

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Real Transport Set

variable {D : Hardware} {S : Section} {p : Shot S} {c : Cell} {s z x y g R Q U G σ : ℝ}

theorem point_floor (hR : 0 < R) (hQ : 0 < Q) (hu : U < Q)
    (hg : 0 < g) (hG : g ^ 2 ≤ G) (hz : 0 < z) (hs : s ∈ Ioc 0 1)
    (hb : s * (Q ^ 2 + R ^ 2 + 2 * G * log (R / z)) ≤ Q ^ 2 - U ^ 2)
    (hx : z ≤ |x|) (hr : |x| ≤ R) (hy : |y| ≤ U) (hp : σ = 0 ∨ 0 < σ * x) :
    s ≤ extendedShare (1 / g ^ 2) R Q σ x y := by
  have hn := abs_pos.mp (hz.trans_le hx)
  by_cases hv : y = 0
  · rw [extendedShare, ite_eq_left ⟨hv, hn, hp⟩]
    exact hs.2
  have hl := log_nonneg ((one_le_div hz).mpr (hx.trans hr))
  have hl' : log R - log x ≤ log (R / z) := by
    have hh := log_le_log hz hx
    rw [log_abs] at hh
    rw [log_div hR.ne' hz.ne']
    linarith
  have hm := log_le_log (abs_pos.mpr hv) (hy.trans hu.le)
  rw [log_abs] at hm
  have ht := abs_pos.mpr (mul_ne_zero hn hv)
  have he : |x * y| < R * Q := by
    rw [abs_mul]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hr (hy.trans_lt hu) (abs_nonneg _) hR
  rw [extendedShare, ite_eq_right (fun h => hv h.1), share, ite_eq_left ⟨ht, he, hp⟩,
    le_div_iff₀ (resistance_pos (by positivity) ht he)]
  have h₁ : 2 * g ^ 2 * (log Q - log y) + Q ^ 2 - U ^ 2 ≤
      2 * g ^ 2 * crossing (1 / g ^ 2) Q x y := by
    rw [crossing, show 2 * g ^ 2 * (log Q - log y + 1 / g ^ 2 *
        (1 - y ^ 2 / Q ^ 2) * (x ^ 2 + Q ^ 2) / 2) =
        2 * g ^ 2 * (log Q - log y) + (1 - y ^ 2 / Q ^ 2) * x ^ 2 + Q ^ 2 - y ^ 2 by
          field_simp
          ring]
    have ha := sq_le_sq.mpr (hy.trans (le_abs_self U))
    have hc : 0 ≤ 1 - y ^ 2 / Q ^ 2 := sub_nonneg.mpr
      ((div_le_one (by positivity)).mpr (sq_le_sq.mpr (hy.trans (hu.le.trans (le_abs_self _)))))
    linarith [mul_nonneg hc (sq_nonneg x)]
  have h₂ : 2 * g ^ 2 * resistance (1 / g ^ 2) R Q (x * y) ≤
      2 * g ^ 2 * (log Q - log y) + (Q ^ 2 + R ^ 2 + 2 * G * log (R / z)) := by
    rw [resistance, mul_add, show 2 * g ^ 2 * (1 / g ^ 2 * (R ^ 2 + Q ^ 2) *
        (1 - (x * y) ^ 2 / (R * Q) ^ 2) / 2) =
        R ^ 2 + Q ^ 2 - (R ^ 2 + Q ^ 2) * ((x * y) ^ 2 / (R * Q) ^ 2) by
          field_simp, log_mul hR.ne' hQ.ne', log_mul hn hv]
    have hc : 0 ≤ (R ^ 2 + Q ^ 2) * ((x * y) ^ 2 / (R * Q) ^ 2) := by positivity
    linarith [mul_le_mul_of_nonneg_left hl' (sq_nonneg g), mul_le_mul_of_nonneg_right hG hl]
  apply le_of_mul_le_mul_left _ (show 0 < 2 * g ^ 2 by positivity)
  linarith only [hb, h₁, mul_le_mul_of_nonneg_left h₂ hs.1.le,
    mul_nonneg (sub_nonneg.mpr hs.2) (mul_nonneg (sq_nonneg g) (sub_nonneg.mpr hm))]

theorem selected_mass (hc : D.matchesCell S p.m p.A p.Z p.u c)
    (hh : D.headroom S z s) (hz : 0 < z) (hs : s ∈ Ioc 0 1)
    (hx : z ≤ |x|) (h : |x - c.d| ≤ c.w + c.b) (hp : σ = 0 ∨ 0 < σ * x) :
    s ≤ extendedShare (1 / (layer D.ℓ p.m) ^ 2) c.R c.Q σ x (c.sourceY x) := by
  obtain ⟨_, hr, hq, _, hb, hw, _, hy, hm⟩ := hc
  have he : |c.sourceY x| ≤ D.sourceHeight S := by
    refine (c.source_bounds h).2.trans ?_
    rw [hy, hm, hw, hb]
    exact source_limit D.P p.state p.current
  have hf : layer D.ℓ p.m ^ 2 ≤ D.ℓ ^ 2 * (1 + S.M ^ 2) := by
    have hf' := pow_le_pow_left₀ (D.layer_pos p.m).le (layer_roof D.guide p.state.1) 2
    have hu : layer D.ℓ S.M ^ 2 = D.ℓ ^ 2 * (1 + S.M ^ 2) := by
      rw [layer, mul_pow, sq_sqrt (by positivity)]
    exact hf'.trans hu.le
  exact point_floor c.span c.depth (by rw [hq]; exact hh.1)
    (D.layer_pos p.m) hf hz hs (by rw [hr, hq, ← mul_assoc 2]; exact hh.2) hx (c.in_cell h).1 he hp

end Fusion.Geometry.Hardware
