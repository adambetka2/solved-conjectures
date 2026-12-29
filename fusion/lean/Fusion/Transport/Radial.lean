module

public import Fusion.Transport.LogSpan

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

variable {S : Cell} {K : Coefficients S} {F : Flux S} {θ : ℝ}

theorem Flux.weighted_integrable (F : Flux S) :
    Integrable (fun z : Rect S => z.1.val ^ 2 + z.2.val ^ 2) (F.heat : Measure (Rect S)) :=
  ((continuous_fst.subtypeVal.pow 2).add (continuous_snd.subtypeVal.pow 2)
    ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem radial_lower {x y r D : ℝ} (hθ : 0 ≤ θ)
    (hr : r = 1 / (1 + θ * (x ^ 2 + y ^ 2))) (he : 1 + θ * (x ^ 2 + y ^ 2) ≤ D) :
    4 / D ^ 2 * (x ^ 2 + y ^ 2) ≤
      4 * r * (x ^ 2 + y ^ 2) - 4 * θ * r ^ 2 * (x ^ 2 - y ^ 2) ^ 2 := by
  have hp : 0 < 1 + θ * (x ^ 2 + y ^ 2) := by positivity
  have hd : 0 < D := hp.trans_le he
  have hb : 1 / D ≤ r := by rw [hr]; exact one_div_le_one_div_of_le hp he
  have hf := pow_le_pow_left₀ (by positivity) hb 2
  rw [div_pow, one_pow] at hf
  have hu := mul_le_mul_of_nonneg_right hf (add_nonneg (sq_nonneg x) (sq_nonneg y))
  have hi : 4 * r * (x ^ 2 + y ^ 2) - 4 * θ * r ^ 2 * (x ^ 2 - y ^ 2) ^ 2 =
      4 * r ^ 2 * (x ^ 2 + y ^ 2) + 16 * θ * r ^ 2 * x ^ 2 * y ^ 2 := by
    rw [hr]
    field_simp
    ring
  rw [hi, show 4 / D ^ 2 = 4 * (1 / D ^ 2) by ring]
  linarith only [hu, show 0 ≤ 16 * θ * r ^ 2 * x ^ 2 * y ^ 2 by positivity]

theorem guided_dissipation (hθ : 0 ≤ θ) (hk : K.guided θ) (z : Rect S) :
    4 / S.factor θ ^ 2 * (z.1.val ^ 2 + z.2.val ^ 2) + -(2 * (S.R + S.Q) * K.V) ≤
      K.applyX (fun t => t ^ 2) z + K.applyY (fun t => t ^ 2) z := by
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  have dx := drift_pair hx (K.range z).2.2.2.1
  have dy := drift_pair hy (K.range z).2.2.2.2
  have he : z.1.val ^ 2 + z.2.val ^ 2 ≤ S.diameterSq :=
    add_le_add (sq_le_sq.mpr (hx.trans (le_abs_self _))) (sq_le_sq.mpr (hy.trans (le_abs_self _)))
  have hb := radial_lower (D := S.factor θ) hθ (hk z).1
    (add_le_add_right (mul_le_mul_of_nonneg_left he hθ) _)
  rw [Coefficients.applyX, Coefficients.applyY, projected_raw, projected_raw, (hk z).2]
  linarith only [dx, dy, hb, sq_nonneg S.a]

theorem Flux.radial_bound (hθ : 0 ≤ θ) (hk : K.guided θ) (hs : F.steady K) :
    F.weighted ≤ F.radial θ K.V := by
  have hb := Flux.radial_transfer hs F.weighted_integrable (guided_dissipation hθ hk)
  change 4 / S.factor θ ^ 2 * F.weighted + -(2 * (S.R + S.Q) * K.V) * load F.heat ≤ _ at hb
  have hx : 0 ≤ S.rawX := S.incident_nonneg fun _ => sq_nonneg _
  have hy : 0 ≤ S.rawY := S.incident_nonneg fun _ => sq_nonneg _
  have hd : 0 < S.factor θ := zero_lt_one.trans_le (S.factor_one hθ)
  rw [div_mul_eq_mul_div, div_add' _ _ _ (by positivity : S.factor θ ^ 2 ≠ 0),
    div_le_iff₀ (by positivity)] at hb
  unfold radial
  linarith only [hb, mul_nonneg (sq_nonneg (S.factor θ)) hx, mul_nonneg (sq_nonneg (S.factor θ)) hy]

end Fusion.Transport
