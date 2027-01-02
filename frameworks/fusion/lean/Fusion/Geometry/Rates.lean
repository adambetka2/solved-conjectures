module

public import Fusion.Geometry.Forecast

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set

namespace Hardware

variable {D : Hardware} {S : Section} {n j : ℕ} {a k ρ t : ℝ}

theorem band_power (hn : n = 1 ∧ 0 < D.P.w ∨ n = D.P.p ∧ 0 < n) :
    ∃ k : ℝ, 0 < k ∧ ∀ t : ℝ, 0 < t →
      2 * (k * t ^ (2 * n)) ≤ D.P.w * t ^ 2 ∨
      0 < D.P.p ∧ 2 * (k * t ^ (2 * n)) ≤ D.P.b * (t ^ 2) ^ D.P.p := by
  rcases hn with ⟨rfl, hw⟩ | ⟨rfl, hp⟩
  · exact ⟨D.P.w / 2, by positivity, fun _ _ => Or.inl (by ring_nf; exact le_rfl)⟩
  · refine ⟨D.P.b / 2, half_pos D.P.width, fun t _ => Or.inr ⟨hp, ?_⟩⟩
    rw [← pow_mul]
    linarith

theorem band_scale (D : Hardware) (S : Section) (hk : 0 < k)
    (hj : j = 2 ∧ S.T < S.L ∨ j = 1 ∧ 0 < D.lowerHeight S) :
    ∃ r : ℝ, 0 < r ∧ ∀ v ∈ Ioc (0 : ℝ) 1,
      r * v ^ j ∈ Ioc 0 (D.P.R * D.C.Q) ∧ 2 * (r * v ^ j) ≤ D.C.Q * (k * v) ∧
      ((S.T < S.L ∧ 4 * D.distanceSum S * (r * v ^ j) ≤ (S.L - S.T) * (k * v) ^ 2) ∨
        2 * (r * v ^ j) ≤ D.lowerHeight S * (k * v)) := by
  let R := min (D.P.R * D.C.Q) (D.C.Q * k / 2)
  have hr : 0 < R := lt_min (mul_pos D.P.span D.depth) (half_pos (mul_pos D.depth hk))
  have h₀ (r : ℝ) (hr' : 0 < r) (ht : r ≤ R) {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) 1)
      (hj' : 0 < j) : r * v ^ j ∈ Ioc 0 (D.P.R * D.C.Q) ∧
      2 * (r * v ^ j) ≤ D.C.Q * (k * v) := by
    obtain ⟨hl,hu⟩ := le_min_iff.mp ht
    refine ⟨⟨mul_pos hr' (pow_pos hv.1 _),
      (mul_le_of_le_one_right hr'.le (pow_le_one₀ hv.1.le hv.2)).trans hl⟩, ?_⟩
    have hc : v ^ j ≤ v := pow_le_of_le_one hv.1.le hv.2 hj'.ne'
    linarith [mul_le_mul_of_nonneg_left hc hr'.le, mul_le_mul_of_nonneg_right hu hv.1.le]
  rcases hj with ⟨rfl, hT⟩ | ⟨rfl, hy⟩
  · have hs := sub_pos.mpr hT
    have hd := D.distance_pos S
    let r := min R ((S.L - S.T) * k ^ 2 / (4 * D.distanceSum S))
    have hr' : 0 < r := lt_min hr (by positivity)
    refine ⟨r, hr', fun v hv => ?_⟩
    obtain ⟨hl,hh⟩ := h₀ r hr' (min_le_left _ _) hv (by decide)
    refine ⟨hl, hh, Or.inl ⟨hT, ?_⟩⟩
    have hu : r * (4 * D.distanceSum S) ≤ (S.L - S.T) * k ^ 2 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg v)]
  · let r := min R (D.lowerHeight S * k / 2)
    have hr' : 0 < r := lt_min hr (by positivity)
    refine ⟨r, hr', fun v hv => ?_⟩
    obtain ⟨hl,hh⟩ := h₀ r hr' (min_le_left _ _) hv (by decide)
    refine ⟨hl, hh, Or.inr ?_⟩
    have hu : r ≤ D.lowerHeight S * k / 2 := min_le_right _ _
    rw [pow_one]
    linarith [mul_le_mul_of_nonneg_right hu hv.1.le]

theorem rate_error (ha : 0 < a) (hρ : 0 < ρ) (ht : 0 < t)
    (hu : a ≤ ρ / D.P.R * t ^ (2 * j * n + 1)) (S : Section) :
    (D.narrow a ha).fixedError S (ρ * (t ^ (2 * n)) ^ j) (t ^ 2) ≤ D.rateFactor S * t ^ 2 := by
  have hr := D.P.span
  have he : layer a S.M / (ρ * (t ^ (2 * n)) ^ j) ≤ Real.sqrt (1 + S.M ^ 2) / D.P.R * t := by
    rw [div_le_iff₀ (by positivity), layer]
    apply le_trans (mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _))
    rw [pow_succ, ← pow_mul, show 2 * n * j = 2 * j * n by ring]
    exact le_of_eq (by ring)
  have h₁ := (D.narrow a ha).P.positive S.M
  change 0 < layer a S.M at h₁
  have h₂ := pow_le_pow_left₀ (div_nonneg h₁.le (by positivity)) he 2
  unfold fixedError rateFactor
  change 4 * t ^ 2 + D.conductanceCost * (layer a S.M / (ρ * (t ^ (2 * n)) ^ j)) ^ 2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left h₂ D.conductance_nonneg]

end Hardware

theorem fixed_rate : FixedRateTarget := by
  intro D S B hb n j hn hj
  obtain ⟨k, hk, hw⟩ := Hardware.band_power hn
  obtain ⟨r, hr, hz⟩ := D.band_scale S hk hj
  refine ⟨r / D.P.R, div_pos hr D.P.span, ?_⟩
  intro t ht a ha hu
  have ht' := ht.1
  obtain ⟨hρ,hq,hl⟩ := hz (t ^ (2 * n)) ⟨by positivity, pow_le_one₀ ht.1.le ht.2⟩
  have hd : (D.narrow a ha).regularBand S (r * (t ^ (2 * n)) ^ j) (t ^ 2) (k * t ^ (2 * n)) :=
    ⟨hρ, ⟨by positivity, pow_le_one₀ ht.1.le ht.2⟩, by positivity, hw t ht.1, hq, hl⟩
  have he := Hardware.rate_error (D := D) ha hr ht.1 hu S
  have hf : (D.narrow a ha).approximates S B (D.rateFactor S * t ^ 2) :=
    Hardware.fixed_transfer B hb (fun _ _ _ _ hc hs σ hσ =>
      (Hardware.pressure_estimate hc hs hd σ hσ).trans he)
  refine ⟨hf, ?_⟩
  intro X Y hx hy
  have hb' (E : Options S) (he : D.available E) :
      |(D.narrow a ha).value B E - D.referenceValue B E| ≤ B.margin (D.rateFactor S * t ^ 2) := by
    have h := (hf.2 E he).2.2.2.2
    rwa [Hardware.referenceValue, Hardware.reference_invariant B hb a ha] at h
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp (hb' X hx)
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp (hb' Y hy)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Fusion.Geometry
