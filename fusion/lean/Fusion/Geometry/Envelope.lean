module

public import Fusion.Geometry.Leverage

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set Real

namespace Hardware

variable {P : Pulse} {S : Section} {B : Limits} {D : Hardware} {δ η ξ ε Q ℓ : ℝ}

theorem finite_depth (P : Pulse) (S : Section) (hη : 0 ≤ η) (hε : 0 < ε) :
    ∃ Q : ℝ, η < Q ∧
      S.L + S.T + S.M * (S.F + S.I) + S.M * (P.w + P.b) ≤ Q ∧
      (angle P.a₀ P.R ^ 2 +
        angle P.a₀ (S.L + S.T + S.M * (S.F + S.I) + S.M * (P.w + P.b)) ^ 2 + 1) /
          (angle (layer P.a₀ S.M) Q) ^ 2 < ε := by
  let Y := S.L + S.T + S.M * (S.F + S.I) + S.M * (P.w + P.b)
  let A := angle P.a₀ P.R ^ 2 + angle P.a₀ Y ^ 2 + 1
  let a := layer P.a₀ S.M
  have ha : 0 < a := P.positive _
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨z, hz⟩ := exists_gt (√(A / ε))
  obtain ⟨Q, hq⟩ := exists_gt (max (max η Y) (a * sinh z))
  obtain ⟨⟨he, hy⟩, h⟩ := show (η < Q ∧ Y < Q) ∧ a * sinh z < Q by
    simpa only [max_lt_iff] using hq
  have hl : z ≤ angle a Q := by
    calc
      z = arsinh (sinh z) := (arsinh_sinh z).symm
      _ ≤ angle a Q := arsinh_le_arsinh.mpr ((le_div_iff₀' ha).mpr h.le)
  have hm := hz.trans_le hl
  have hu := pow_lt_pow_left₀ hm (sqrt_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)
  rw [sq_sqrt (div_nonneg hA.le hε.le)] at hu
  refine ⟨Q, he, hy.le, ?_⟩
  change A / angle a Q ^ 2 < ε
  rw [div_lt_iff₀ (pow_pos (angle_pos ha (hη.trans_lt he)) _), mul_comm]
  exact (div_lt_iff₀ hε).mp hu

theorem finite_guide (P : Pulse) (S : Section) (hQ : 0 < Q) (hε : 0 < ε) :
    ∃ ℓ : ℝ, 0 < ℓ ∧
      let C := (P.R ^ 2 + Q ^ 2) / (4 * ℓ ^ 2 * (1 - penalty ℓ P.R Q))
      3 * C / angle (layer P.a₀ S.M) P.R < ε ∧
      2 * (1 + 3 * (angle P.a₀ P.R + angle P.a₀ Q)) * C ≤ 1 := by
  let A := P.R ^ 2 + Q ^ 2
  let N := angle (layer P.a₀ S.M) P.R
  let U := 2 * (1 + 3 * (angle P.a₀ P.R + angle P.a₀ Q))
  have hA : 0 < A := by unfold A; positivity
  have hN : 0 < N := angle_pos (P.positive _) P.span
  have hU : 0 < U := by
    unfold U
    have hr := angle_pos P.layer_pos P.span
    have hq := angle_pos P.layer_pos hQ
    positivity
  let k := min (ε * N / 3) (1 / U)
  have hk : 0 < k := lt_min (by positivity) (by positivity)
  obtain ⟨v, h⟩ := exists_gt (max A (A / k))
  obtain ⟨hv, hv'⟩ := max_lt_iff.mp h
  have hv₀ := hA.trans hv
  let ℓ := √v
  have hl : 0 < ℓ := sqrt_pos.mpr hv₀
  have hl' : ℓ ^ 2 = v := sq_sqrt hv₀.le
  have hp : penalty ℓ P.R Q ≤ 1 / 2 := by
    unfold penalty
    apply (div_le_iff₀ (by positivity)).mpr
    unfold A at hv
    linarith
  have hd : v ≤ 4 * ℓ ^ 2 * (1 - penalty ℓ P.R Q) := by
    rw [hl']
    nlinarith
  have hc : A / (4 * ℓ ^ 2 * (1 - penalty ℓ P.R Q)) < k := by
    apply (div_lt_iff₀ (hv₀.trans_le hd)).mpr
    exact ((div_lt_iff₀' hk).mp hv').trans_le (mul_le_mul_of_nonneg_left hd hk.le)
  obtain ⟨hc₁, hc₂⟩ := lt_min_iff.mp hc
  refine ⟨ℓ, hl, (div_lt_iff₀ hN).mpr ?_, (le_div_iff₀' hU).mp hc₂.le⟩
  change 3 * (A / _) < ε * N
  linarith

theorem finite_plate (P : Pulse) (S : Section) (hδ : δ ∈ Ico 0 P.R) (hη : 0 ≤ η) (hQ : η < Q) :
    ∃ C : Plate, C.δ = δ ∧ C.η = η ∧ C.Q = Q ∧
      P.R + S.M * Q + S.F + S.I + 2 * S.M * S.T < C.D ∧
      S.M * C.D + S.M * (S.F + S.I) + S.T + Q ≤ C.B := by
  obtain ⟨d, hd⟩ := exists_gt (max 0 (P.R + S.M * Q + S.F + S.I + 2 * S.M * S.T))
  obtain ⟨b, hb⟩ := exists_gt (max 0 (S.M * d + S.M * (S.F + S.I) + S.T + Q))
  exact ⟨⟨d, b, Q, δ, η, (max_lt_iff.mp hd).1, (max_lt_iff.mp hb).1, hδ.1, hη, hQ⟩,
    rfl, rfl, rfl, (max_lt_iff.mp hd).2, (max_lt_iff.mp hb).2.le⟩

end Hardware

theorem finite_envelope : EnvelopeTarget := by
  intro P S B δ η ξ hf hδ hη hξ
  have ha := B.alpha_pos
  have hg := B.gamma_pos
  let ε := min ξ (min (ξ * B.α / 2) (ξ * B.γ))
  have hε : 0 < ε := lt_min hξ (lt_min (by positivity) (by positivity))
  obtain ⟨Q, hQ, hy, hq⟩ := Hardware.finite_depth P S hη hε
  obtain ⟨ℓ, hℓ, he, hk⟩ := Hardware.finite_guide P S (hη.trans_lt hQ) hε
  obtain ⟨C, rfl, rfl, rfl, hd, hb⟩ := Hardware.finite_plate P S hδ hη hQ
  let D : Hardware := ⟨P, C, ℓ, hℓ, hδ.2⟩
  have hx : D.defectCap S < ε := he
  have hw : D.wallCap S < ε := by
    refine lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt ?_ hq)
    exact div_le_div_of_nonneg_right (add_le_add_right hk _) (sq_nonneg _)
  have he₁ : ε ≤ ξ := min_le_left _ _
  have he₂ : ε ≤ ξ * B.α / 2 := min_le_of_right_le (min_le_left _ _)
  have he₃ : ε ≤ ξ * B.γ := min_le_of_right_le (min_le_right _ _)
  refine ⟨D, rfl, rfl, rfl, ⟨hf, hy⟩, ⟨hd, hb⟩, ?_, ?_⟩
  · rw [Hardware.lowerCost, div_lt_iff₀ ha]
    linarith
  · rw [Hardware.upperCost, max_lt_iff, max_lt_iff, div_lt_iff₀ (by positivity),
      div_lt_iff₀ hg]
    exact ⟨by linarith, hw.trans_le he₃, hw.trans_le he₁⟩

end Fusion.Geometry
