module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ClampedPlate

lemma am_gm_three_of_prod_one {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hprod : a * b * c = 1) : 3 ≤ a + b + c := by
  set x : ℝ := a ^ ((1 : ℝ) / 3)
  set y : ℝ := b ^ ((1 : ℝ) / 3)
  set z : ℝ := c ^ ((1 : ℝ) / 3)
  have hx : 0 < x := Real.rpow_pos_of_pos ha _
  have hy : 0 < y := Real.rpow_pos_of_pos hb _
  have hz : 0 < z := Real.rpow_pos_of_pos hc _
  have hx3 : x ^ 3 = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha)]; norm_num
  have hy3 : y ^ 3 = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hb)]; norm_num
  have hz3 : z ^ 3 = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hc)]; norm_num
  have hxyz3 : (x * y * z) ^ 3 = 1 := by
    calc (x * y * z) ^ 3 = x ^ 3 * y ^ 3 * z ^ 3 := by ring
      _ = a * b * c := by rw [hx3, hy3, hz3]
      _ = 1 := hprod
  have hxyz : x * y * z = 1 := by
    have hpos : 0 < x * y * z := by positivity
    have hfac : (x * y * z - 1) * ((x * y * z) ^ 2 + x * y * z + 1) = 0 := by linarith
    have hq : 0 < (x * y * z) ^ 2 + x * y * z + 1 := by nlinarith
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · linarith
  have hid :
      a + b + c - 3 = (1 / 2 : ℝ) * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by
    rw [← hx3, ← hy3, ← hz3]
    have h3 : (3 : ℝ) = 3 * (x * y * z) := by rw [hxyz, mul_one]
    rw [h3]
    ring
  have hnn : 0 ≤ (1 / 2 : ℝ) * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by
    positivity
  linarith

lemma cs_quadratic_nonneg {a b pv pw pvw : ℝ}
    (ha : 0 < a) (hpv : 0 ≤ pv) (hpw : 0 ≤ pw) (hcs : pvw ^ 2 ≤ pv * pw) :
    0 ≤ a * pw + 2 * b * pvw + b ^ 2 / a * pv := by
  by_cases hpw0 : pw = 0
  · subst hpw0
    have hpvw0 : pvw = 0 := by nlinarith
    subst hpvw0
    have : 0 ≤ b ^ 2 / a * pv := by positivity
    linarith
  · have hpw_pos : 0 < pw := lt_of_le_of_ne hpw (Ne.symm hpw0)
    have hden : 0 < a * pw := mul_pos ha hpw_pos
    have hident :
        a * pw + 2 * b * pvw + b ^ 2 / a * pv =
          ((a * pw + b * pvw) ^ 2 + b ^ 2 * (pv * pw - pvw ^ 2)) / (a * pw) := by
      field_simp
      ring
    rw [hident]
    apply div_nonneg
    · have h1 : 0 ≤ (a * pw + b * pvw) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ b ^ 2 * (pv * pw - pvw ^ 2) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hcs)
      linarith
    · exact le_of_lt hden

theorem harmonic_mean_symmetry_gap {ι : Type*} [Fintype ι] [Nonempty ι]
    (c pv pw pvw : ι → ℝ) (φ Pv : ℝ)
    (hc : ∀ i, φ < c i)
    (hpv_nonneg : ∀ i, 0 ≤ pv i)
    (hpw_nonneg : ∀ i, 0 ≤ pw i)
    (hcs : ∀ i, pvw i ^ 2 ≤ pv i * pw i)
    (hpv_eq : ∀ i, pv i = Pv / (Fintype.card ι : ℝ))
    (horth : ∑ i : ι, pvw i = 0) :
    (φ + (Fintype.card ι : ℝ) / ∑ i : ι, (c i - φ)⁻¹) * Pv + φ * ∑ i : ι, pw i ≤
      ∑ i : ι, c i * (pv i + 2 * pvw i + pw i) := by
  set H : ℝ := (Fintype.card ι : ℝ) / ∑ i : ι, (c i - φ)⁻¹
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hS_pos : 0 < ∑ i : ι, (c i - φ)⁻¹ :=
    Finset.sum_pos (fun i _ => inv_pos.mpr (sub_pos.mpr (hc i))) Finset.univ_nonempty
  set k : ℝ := φ + H
  have hshift :
      ∑ i : ι, c i * (pv i + 2 * pvw i + pw i) =
        ∑ i : ι, (c i * pv i + 2 * (c i - k) * pvw i + c i * pw i) := by
    have h1 : ∑ i : ι, 2 * k * pvw i = 0 := by
      rw [← Finset.mul_sum, horth, mul_zero]
    have h2 :
        ∑ i : ι, c i * (pv i + 2 * pvw i + pw i) -
          ∑ i : ι, (c i * pv i + 2 * (c i - k) * pvw i + c i * pw i) =
          ∑ i : ι, 2 * k * pvw i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    linarith
  rw [hshift]
  have hterm :
      ∀ i : ι,
        (c i - (c i - k) ^ 2 / (c i - φ)) * pv i + φ * pw i ≤
          c i * pv i + 2 * (c i - k) * pvw i + c i * pw i := by
    intro i
    have hq := cs_quadratic_nonneg (a := c i - φ) (b := c i - k)
      (sub_pos.mpr (hc i)) (hpv_nonneg i) (hpw_nonneg i) (hcs i)
    linarith
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  refine le_trans ?_ hsum_le
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcoeff :
      ∀ i : ι,
        c i - (c i - k) ^ 2 / (c i - φ) = φ + 2 * H - H ^ 2 * (c i - φ)⁻¹ := by
    intro i
    have hci : c i - φ ≠ 0 := ne_of_gt (sub_pos.mpr (hc i))
    have hck : c i - k = (c i - φ) - H := by simp only [k]; ring
    rw [hck]
    field_simp [hci]
    ring
  have hleft :
      ∑ i : ι, (c i - (c i - k) ^ 2 / (c i - φ)) * pv i = (φ + H) * Pv := by
    simp_rw [hcoeff, hpv_eq]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hHmul : H * ∑ i : ι, (c i - φ)⁻¹ = (Fintype.card ι : ℝ) := by
      simp only [H]
      exact div_mul_cancel₀ _ (ne_of_gt hS_pos)
    have hH2 : H ^ 2 * ∑ i : ι, (c i - φ)⁻¹ = H * (Fintype.card ι : ℝ) := by
      calc
        H ^ 2 * ∑ i : ι, (c i - φ)⁻¹ = H * (H * ∑ i : ι, (c i - φ)⁻¹) := by ring
        _ = H * (Fintype.card ι : ℝ) := by rw [hHmul]
    rw [hH2]
    field_simp [ne_of_gt hd_pos]
    ring
  rw [hleft]

lemma harmonic_mean_two (c₁ c₂ φ : ℝ) (h1 : φ < c₁) (h2 : φ < c₂) (hprod : c₁ * c₂ = 1) :
    φ + (2 : ℝ) / ((c₁ - φ)⁻¹ + (c₂ - φ)⁻¹) = (1 - ((c₁ + c₂) / 2) * φ) / ((c₁ + c₂) / 2 - φ) := by
  set C : ℝ := (c₁ + c₂) / 2
  have h1' : c₁ - φ ≠ 0 := ne_of_gt (sub_pos.mpr h1)
  have h2' : c₂ - φ ≠ 0 := ne_of_gt (sub_pos.mpr h2)
  have hC : C - φ ≠ 0 := ne_of_gt (by simp only [C]; linarith)
  have hsum : c₁ + c₂ = 2 * C := by simp only [C]; ring
  have hden : (c₁ - φ)⁻¹ + (c₂ - φ)⁻¹ = (2 * (C - φ)) / ((c₁ - φ) * (c₂ - φ)) := by
    field_simp [h1', h2']
    linarith
  have hprod_sub : (c₁ - φ) * (c₂ - φ) = 1 - 2 * C * φ + φ ^ 2 := by
    have : (c₁ - φ) * (c₂ - φ) = c₁ * c₂ - φ * (c₁ + c₂) + φ ^ 2 := by ring
    rw [this, hprod, hsum]; ring
  rw [hden, div_div_eq_mul_div]
  have h2C : 2 * (C - φ) ≠ 0 := mul_ne_zero (by norm_num) hC
  field_simp [h2C, hC]
  rw [hprod_sub]
  ring

theorem harmonic_mean_symmetry_gap_two
    (c₁ c₂ pv₁ pv₂ pw₁ pw₂ pvw₁ pvw₂ φ Pv : ℝ)
    (hc₁ : φ < c₁) (hc₂ : φ < c₂) (hprod : c₁ * c₂ = 1)
    (hpv₁ : 0 ≤ pv₁) (hpv₂ : 0 ≤ pv₂)
    (hpw₁ : 0 ≤ pw₁) (hpw₂ : 0 ≤ pw₂)
    (hcs₁ : pvw₁ ^ 2 ≤ pv₁ * pw₁) (hcs₂ : pvw₂ ^ 2 ≤ pv₂ * pw₂)
    (heq₁ : pv₁ = Pv / 2) (heq₂ : pv₂ = Pv / 2)
    (horth : pvw₁ + pvw₂ = 0) :
    ((1 - ((c₁ + c₂) / 2) * φ) / ((c₁ + c₂) / 2 - φ)) * Pv + φ * (pw₁ + pw₂) ≤
      c₁ * (pv₁ + 2 * pvw₁ + pw₁) + c₂ * (pv₂ + 2 * pvw₂ + pw₂) := by
  have hgen := harmonic_mean_symmetry_gap (ι := Fin 2)
    ![c₁, c₂] ![pv₁, pv₂] ![pw₁, pw₂] ![pvw₁, pvw₂] φ Pv
    (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> simp [heq₁, heq₂])
    (by simp [Fin.sum_univ_two, horth])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fintype.card_fin, Nat.cast_ofNat] at hgen
  rw [harmonic_mean_two c₁ c₂ φ hc₁ hc₂ hprod] at hgen
  exact hgen

theorem plate2d_unit_area_algebra
    (c₁ c₂ L₀ nv nw pv₁ pv₂ pw₁ pw₂ pvw₁ pvw₂ mv mw : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hprod : c₁ * c₂ = 1)
    (hL₀_le : L₀ ≤ (128 / 9 : ℝ) * Real.pi ^ 4)
    (hnv : 0 ≤ nv) (hnw : 0 ≤ nw)
    (hpv₁ : 0 ≤ pv₁) (hpv₂ : 0 ≤ pv₂)
    (hpw₁ : 0 ≤ pw₁) (hpw₂ : 0 ≤ pw₂)
    (hcs₁ : pvw₁ ^ 2 ≤ pv₁ * pw₁) (hcs₂ : pvw₂ ^ 2 ≤ pv₂ * pw₂)
    (heq : pv₁ = pv₂)
    (horth : pvw₁ + pvw₂ = 0)
    (hmv : 2 * Real.pi ^ 4 * nv ≤ mv)
    (hmw : 2 * Real.pi ^ 4 * nw ≤ mw)
    (hQ₀v : L₀ * nv ≤ (pv₁ + pv₂) + 10 * Real.pi ^ 4 * nv + mv)
    (hgapw : 70 * Real.pi ^ 4 * nw ≤ pw₁ + pw₂) :
    (L₀ + 7 * Real.pi ^ 4 * ((c₁ + c₂) / 2 - 1)) * (nv + nw) ≤
      c₁ * (pv₁ + 2 * pvw₁ + pw₁) + c₂ * (pv₂ + 2 * pvw₂ + pw₂) +
        5 * Real.pi ^ 4 * (c₁ + c₂) * (nv + nw) + (mv + mw) := by
  set C : ℝ := (c₁ + c₂) / 2
  set P4 : ℝ := Real.pi ^ 4
  have hP4 : 0 < P4 := pow_pos Real.pi_pos 4
  have hC1 : 1 ≤ C := by
    have hsq : 4 ≤ (c₁ + c₂) ^ 2 := by nlinarith only [sq_nonneg (c₁ - c₂), hprod]
    have hpos : 0 < c₁ + c₂ := by linarith only [hc₁, hc₂]
    have h2 : 2 ≤ c₁ + c₂ := by nlinarith only [hsq, hpos]
    simp only [C]; linarith only [h2]
  have hsum : c₁ + c₂ = 2 * C := by simp only [C]; ring
  set Pv : ℝ := pv₁ + pv₂
  set Pw : ℝ := pw₁ + pw₂
  have heq₁ : pv₁ = Pv / 2 := by simp only [Pv]; linarith only [heq]
  have heq₂ : pv₂ = Pv / 2 := by simp only [Pv]; linarith only [heq]
  set Δv : ℝ := Pv + 10 * P4 * nv + mv - L₀ * nv
  have hΔv : 0 ≤ Δv := by simp only [Δv, Pv, P4]; linarith only [hQ₀v]
  have hPv_eq : Pv = Δv + (L₀ - 10 * P4) * nv - mv := by simp only [Δv]; ring
  have h5 : 5 * P4 * (c₁ + c₂) * (nv + nw) = 10 * P4 * C * nv + 10 * P4 * C * nw := by
    rw [hsum]; ring
  by_cases hC2 : 2 ≤ C
  · have hhm := harmonic_mean_symmetry_gap_two c₁ c₂ pv₁ pv₂ pw₁ pw₂ pvw₁ pvw₂ 0 Pv
      hc₁ hc₂ hprod hpv₁ hpv₂ hpw₁ hpw₂ hcs₁ hcs₂ heq₁ heq₂ horth
    change ((1 - C * 0) / (C - 0)) * Pv + 0 * Pw ≤ _ at hhm
    have hCpos : 0 < C := by linarith only [hC2]
    have hθ : (1 - C * 0) / (C - 0) = C⁻¹ := by
      simp [one_div]
    rw [hθ, zero_mul, add_zero] at hhm
    have hCinv_pos : 0 < C⁻¹ := inv_pos.mpr hCpos
    have hCinv_le : C⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hC2
    have h1m : 1 - C⁻¹ = (C - 1) * C⁻¹ := by
      field_simp [ne_of_gt hCpos]
    have hV :
        (L₀ + 7 * P4 * (C - 1)) * nv ≤ C⁻¹ * Pv + 10 * P4 * C * nv + mv := by
      have h1 :
          C⁻¹ * Pv + 10 * P4 * C * nv + mv - L₀ * nv =
            C⁻¹ * Δv + (1 - C⁻¹) * (mv - 2 * P4 * nv) +
              (10 * P4 * (C - 1) - (1 - C⁻¹) * (L₀ - 12 * P4)) * nv := by
        rw [hPv_eq]; ring
      have h1' :
          10 * P4 * (C - 1) - (1 - C⁻¹) * (L₀ - 12 * P4) =
            (C - 1) * (10 * P4 - C⁻¹ * (L₀ - 12 * P4)) := by
        rw [h1m]; ring
      have h2 : 0 ≤ C⁻¹ * Δv := mul_nonneg (le_of_lt hCinv_pos) hΔv
      have h3 : 0 ≤ (1 - C⁻¹) * (mv - 2 * P4 * nv) :=
        mul_nonneg (by linarith only [hCinv_le]) (by linarith only [hmv])
      have h4 : 7 * P4 ≤ 10 * P4 - C⁻¹ * (L₀ - 12 * P4) := by
        by_cases hL12 : 12 * P4 ≤ L₀
        · have : C⁻¹ * (L₀ - 12 * P4) ≤ (1 / 2) * ((128 / 9 - 12) * P4) := by
            nlinarith only [hCinv_le, hCinv_pos, hL₀_le, hL12]
          linarith only [this, hP4]
        · have : C⁻¹ * (L₀ - 12 * P4) ≤ 0 := by nlinarith only [hCinv_pos, hL12]
          linarith only [this, hP4]
      have h5' : 7 * P4 * (C - 1) * nv ≤ (C - 1) * (10 * P4 - C⁻¹ * (L₀ - 12 * P4)) * nv := by
        have hnn : 0 ≤ (C - 1) * nv := mul_nonneg (by linarith only [hC1]) hnv
        nlinarith only [h4, hnn]
      rw [h1'] at h1
      linarith only [h1, h2, h3, h5']
    have hW : (L₀ + 7 * P4 * (C - 1)) * nw ≤ 10 * P4 * C * nw + mw := by
      have hcoeff : L₀ + 7 * P4 * (C - 1) ≤ 10 * P4 * C + 2 * P4 := by
        nlinarith only [hL₀_le, hC2, hP4]
      nlinarith only [hcoeff, hmw, hnw]
    linarith only [hhm, hV, hW, h5]
  · push Not at hC2
    have hφc₁ : (1 / 10 : ℝ) < c₁ := by
      by_contra hle
      push Not at hle
      have hc₂_ge : 10 ≤ c₂ := by nlinarith only [hle, hprod, hc₁]
      linarith only [hc₁, hc₂_ge, hsum, hC2]
    have hφc₂ : (1 / 10 : ℝ) < c₂ := by
      by_contra hle
      push Not at hle
      have hc₁_ge : 10 ≤ c₁ := by nlinarith only [hle, hprod, hc₂]
      linarith only [hc₂, hc₁_ge, hsum, hC2]
    have hhm := harmonic_mean_symmetry_gap_two c₁ c₂ pv₁ pv₂ pw₁ pw₂ pvw₁ pvw₂ (1 / 10) Pv
      hφc₁ hφc₂ hprod hpv₁ hpv₂ hpw₁ hpw₂ hcs₁ hcs₂ heq₁ heq₂ horth
    change ((1 - C * (1 / 10)) / (C - 1 / 10)) * Pv + (1 / 10) * Pw ≤ _ at hhm
    set θ : ℝ := (1 - C * (1 / 10)) / (C - 1 / 10)
    have hden_pos : 0 < C - 1 / 10 := by linarith only [hC1]
    have hθ_pos : 0 < θ := div_pos (by linarith only [hC2]) hden_pos
    have hθ_le1 : θ ≤ 1 := (div_le_one hden_pos).mpr (by linarith only [hC1])
    have h1mθ : 1 - θ = (C - 1) * ((11 / 10 : ℝ) / (C - 1 / 10)) := by
      have hθm : θ * (C - 1 / 10) = 1 - C * (1 / 10) := div_mul_cancel₀ _ (ne_of_gt hden_pos)
      rw [← mul_div_assoc, eq_div_iff (ne_of_gt hden_pos)]
      have : (1 - θ) * (C - 1 / 10) = (C - 1 / 10) - θ * (C - 1 / 10) := by ring
      rw [this, hθm]; ring
    have hfac_le : (11 / 10 : ℝ) / (C - 1 / 10) ≤ 11 / 9 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 9)]
      linarith only [hC1]
    have hV :
        (L₀ + 7 * P4 * (C - 1)) * nv ≤ θ * Pv + 10 * P4 * C * nv + mv := by
      have h1 :
          θ * Pv + 10 * P4 * C * nv + mv - L₀ * nv =
            θ * Δv + (1 - θ) * (mv - 2 * P4 * nv) +
              (10 * P4 * (C - 1) - (1 - θ) * (L₀ - 12 * P4)) * nv := by
        rw [hPv_eq]; ring
      have h1' :
          10 * P4 * (C - 1) - (1 - θ) * (L₀ - 12 * P4) =
            (C - 1) * (10 * P4 - ((11 / 10 : ℝ) / (C - 1 / 10)) * (L₀ - 12 * P4)) := by
        rw [h1mθ]; ring
      have h2 : 0 ≤ θ * Δv := mul_nonneg (le_of_lt hθ_pos) hΔv
      have h3 : 0 ≤ (1 - θ) * (mv - 2 * P4 * nv) :=
        mul_nonneg (by linarith only [hθ_le1]) (by linarith only [hmv])
      have hfp : 0 < (11 / 10 : ℝ) / (C - 1 / 10) := div_pos (by norm_num) hden_pos
      have h4 : 7 * P4 ≤ 10 * P4 - ((11 / 10 : ℝ) / (C - 1 / 10)) * (L₀ - 12 * P4) := by
        by_cases hL12 : 12 * P4 ≤ L₀
        · have : ((11 / 10 : ℝ) / (C - 1 / 10)) * (L₀ - 12 * P4) ≤
              (11 / 9) * ((128 / 9 - 12) * P4) := by
            nlinarith only [hfac_le, hfp, hL₀_le, hL12]
          linarith only [this, hP4]
        · have : ((11 / 10 : ℝ) / (C - 1 / 10)) * (L₀ - 12 * P4) ≤ 0 := by
            nlinarith only [hfp, hL12]
          linarith only [this, hP4]
      have h5' : 7 * P4 * (C - 1) * nv ≤
          (C - 1) * (10 * P4 - ((11 / 10 : ℝ) / (C - 1 / 10)) * (L₀ - 12 * P4)) * nv := by
        have hnn : 0 ≤ (C - 1) * nv := mul_nonneg (by linarith only [hC1]) hnv
        nlinarith only [h4, hnn]
      rw [h1'] at h1
      linarith only [h1, h2, h3, h5']
    have hW :
        (L₀ + 7 * P4 * (C - 1)) * nw ≤ (1 / 10) * Pw + 10 * P4 * C * nw + mw := by
      have h1 : 7 * P4 * nw ≤ (1 / 10) * Pw := by linarith only [hgapw]
      have h2 : L₀ + 7 * P4 * (C - 1) ≤ 7 * P4 + 10 * P4 * C + 2 * P4 := by
        nlinarith only [hL₀_le, hC1, hP4]
      nlinarith only [h1, h2, hmw, hnw]
    linarith only [hhm, hV, hW, h5]

lemma buckling_poly_bound {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2 / 35)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 3) :
    (1 / 4 : ℝ) ≤
      8 * (2 + t) - (5 + x) - 3 * (2 + t) * (2 - 10 * t) * x -
        (5 / 13 : ℝ) * (2 + t) * (3 + 8 * t - x) ^ 2 := by
  set f0 : ℝ := 8 * (2 + t) - 5 - (5 / 13 : ℝ) * (2 + t) * (3 + 8 * t) ^ 2
  set f1 : ℝ := 8 * (2 + t) - (5 + 1 / 3) - (2 + t) * (2 - 10 * t) -
    (5 / 13 : ℝ) * (2 + t) * (3 + 8 * t - 1 / 3) ^ 2
  have hconc :
      8 * (2 + t) - (5 + x) - 3 * (2 + t) * (2 - 10 * t) * x -
        (5 / 13 : ℝ) * (2 + t) * (3 + 8 * t - x) ^ 2 =
        (1 - 3 * x) * f0 + (3 * x) * f1 + (5 / 13 : ℝ) * (2 + t) * x * (1 / 3 - x) := by
    simp only [f0, f1]
    ring
  have ht2 : t ^ 2 ≤ (2 / 35 : ℝ) ^ 2 := by nlinarith only [ht0, ht1]
  have ht3 : t ^ 3 ≤ (2 / 35 : ℝ) ^ 3 := by
    have : t ^ 3 = t * t ^ 2 := by ring
    rw [this]; nlinarith only [ht0, ht1, ht2]
  have hf0 : (1 / 4 : ℝ) ≤ f0 := by
    have heq : f0 - 1 / 4 =
        (199 / 52 : ℝ) - (421 / 13 : ℝ) * t - (880 / 13 : ℝ) * t ^ 2 - (320 / 13 : ℝ) * t ^ 3 := by
      simp only [f0]; ring
    linarith only [heq, ht1, ht2, ht3]
  have hf1 : (1 / 4 : ℝ) ≤ f1 := by
    have heq : f1 - 1 / 4 =
        (443 / 468 : ℝ) - (86 / 9 : ℝ) * t - (2170 / 39 : ℝ) * t ^ 2 - (320 / 13 : ℝ) * t ^ 3 := by
      simp only [f1]; ring
    linarith only [heq, ht1, ht2, ht3]
  have hrem : 0 ≤ (5 / 13 : ℝ) * (2 + t) * x * (1 / 3 - x) := by
    have h1 : 0 ≤ (2 + t) := by linarith only [ht0]
    have h2 : 0 ≤ 1 / 3 - x := by linarith only [hx1]
    positivity
  rw [hconc]
  nlinarith only [hf0, hf1, hrem, hx0, hx1]

theorem buckling2d_unit_area_algebra
    (s L₀ d1v d2v d1w d2w d1vw d2vw r1v r2v r1w r2w r1vw r2vw mv mw : ℝ)
    (hs1 : 1 ≤ s) (hs_le : s ≤ 7 / 5)
    (hL₀_ge : 5 * Real.pi ^ 2 ≤ L₀) (hL₀_le : L₀ ≤ (16 / 3 : ℝ) * Real.pi ^ 2)
    (hd1v : 0 ≤ d1v) (hd2v : 0 ≤ d2v) (hd1w : 0 ≤ d1w) (hd2w : 0 ≤ d2w)
    (hdeqv : d1v = d2v) (hdeqw : d1w = d2w)
    (hdcs₁ : d1vw ^ 2 ≤ d1v * d1w) (hdorth : d1vw + d2vw = 0)
    (hr1v : 0 ≤ r1v) (hr2v : 0 ≤ r2v) (hr1w : 0 ≤ r1w) (hr2w : 0 ≤ r2w)
    (hreqv : r1v = r2v)
    (hrcs₁ : r1vw ^ 2 ≤ r1v * r1w) (hrcs₂ : r2vw ^ 2 ≤ r2v * r2w) (hrorth : r1vw + r2vw = 0)
    (hmv : Real.pi ^ 2 * (d1v + d2v) ≤ mv)
    (hmw : Real.pi ^ 2 * (d1w + d2w) ≤ mw)
    (hQ₀v : L₀ * (d1v + d2v) ≤ (r1v + r2v) + 4 * Real.pi ^ 2 * (d1v + d2v) + mv)
    (hgapw : 6 * Real.pi ^ 2 * (d1w + d2w) ≤ r1w + r2w) :
    (L₀ + (1 / 6 : ℝ) * Real.pi ^ 2 * ((s + s⁻¹) / 2 - 1)) *
      (s⁻¹ * (d1v + 2 * d1vw + d1w) + s * (d2v + 2 * d2vw + d2w)) ≤
      (s ^ 2)⁻¹ * (r1v + 2 * r1vw + r1w) + s ^ 2 * (r2v + 2 * r2vw + r2w) +
        4 * Real.pi ^ 2 * ((s ^ 2)⁻¹ * (d1v + 2 * d1vw + d1w) + s ^ 2 * (d2v + 2 * d2vw + d2w)) +
        (mv + mw) := by
  set c₂ : ℝ := (s + s⁻¹) / 2
  set c₁ : ℝ := (s ^ 2)⁻¹
  set c₂' : ℝ := s ^ 2
  set Dt : ℝ := s⁻¹ * (d1v + 2 * d1vw + d1w) + s * (d2v + 2 * d2vw + d2w)
  set P2 : ℝ := Real.pi ^ 2
  have hP2 : 0 < P2 := pow_pos Real.pi_pos 2
  have hs_pos : 0 < s := by linarith only [hs1]
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hprod : c₁ * c₂' = 1 := by simp only [c₁, c₂']; field_simp [hs_ne]
  set C4 : ℝ := (c₁ + c₂') / 2
  set s₂ : ℝ := (s - s⁻¹) / 2
  set s₄ : ℝ := (c₂' - c₁) / 2
  have hC4_eq : C4 = 2 * c₂ ^ 2 - 1 := by
    simp only [C4, c₁, c₂', c₂]; field_simp [hs_ne]; ring
  have hc₂_ge1 : 1 ≤ c₂ := by
    have h1 : 0 ≤ (s - 1) ^ 2 / s := div_nonneg (sq_nonneg _) (le_of_lt hs_pos)
    have h2 : s + s⁻¹ - 2 = (s - 1) ^ 2 / s := by field_simp [hs_ne]; ring
    simp only [c₂]; linarith only [h1, h2]
  have hc₂_le : c₂ ≤ 37 / 35 := by
    have h1 : 0 ≤ (7 / 5 - s) * (s - 5 / 7) / s :=
      div_nonneg (mul_nonneg (by linarith only [hs_le]) (by linarith only [hs1])) (le_of_lt hs_pos)
    have h2 : (7 / 5 + 5 / 7) - (s + s⁻¹) = (7 / 5 - s) * (s - 5 / 7) / s := by
      field_simp [hs_ne]; ring
    simp only [c₂]; linarith only [h1, h2]
  have hs₂_sq : s₂ ^ 2 = c₂ ^ 2 - 1 := by
    simp only [s₂, c₂]; field_simp [hs_ne]; ring
  have hs₄_eq : s₄ = 2 * s₂ * c₂ := by
    simp only [s₄, s₂, c₁, c₂', c₂]; field_simp [hs_ne]; ring
  have hC4_ge1 : 1 ≤ C4 := by rw [hC4_eq]; nlinarith only [hc₂_ge1]
  have hφc₁ : (1 / 2 : ℝ) < c₁ := by
    simp only [c₁]
    rw [lt_inv_comm₀ (by norm_num) (pow_pos hs_pos 2)]
    nlinarith only [hs1, hs_le]
  have hφc₂ : (1 / 2 : ℝ) < c₂' := by simp only [c₂']; nlinarith only [hs1]
  set Dv : ℝ := d1v + d2v
  set Dw : ℝ := d1w + d2w
  set Rv : ℝ := r1v + r2v
  set Rw : ℝ := r1w + r2w
  have hDv : 0 ≤ Dv := by simp only [Dv]; linarith only [hd1v, hd2v]
  have hDw : 0 ≤ Dw := by simp only [Dw]; linarith only [hd1w, hd2w]
  have hreq₁ : r1v = Rv / 2 := by simp only [Rv]; linarith only [hreqv]
  have hreq₂ : r2v = Rv / 2 := by simp only [Rv]; linarith only [hreqv]
  have hhm := harmonic_mean_symmetry_gap_two c₁ c₂' r1v r2v r1w r2w r1vw r2vw (1 / 2) Rv
    hφc₁ hφc₂ hprod hr1v hr2v hr1w hr2w hrcs₁ hrcs₂ hreq₁ hreq₂ hrorth
  change ((1 - C4 * (1 / 2)) / (C4 - 1 / 2)) * Rv + (1 / 2) * Rw ≤ _ at hhm
  set θ : ℝ := (1 - C4 * (1 / 2)) / (C4 - 1 / 2)
  have hden_pos : 0 < C4 - 1 / 2 := by linarith only [hC4_ge1]
  have hC4_le : C4 ≤ 1513 / 1225 := by rw [hC4_eq]; nlinarith only [hc₂_ge1, hc₂_le]
  have hθ_pos : 0 < θ := div_pos (by linarith only [hC4_le]) hden_pos
  have hθ_le1 : θ ≤ 1 := (div_le_one hden_pos).mpr (by linarith only [hC4_ge1])
  have h1mθ : 1 - θ = (C4 - 1) * ((3 / 2 : ℝ) / (C4 - 1 / 2)) := by
    have hθm : θ * (C4 - 1 / 2) = 1 - C4 * (1 / 2) := div_mul_cancel₀ _ (ne_of_gt hden_pos)
    rw [← mul_div_assoc, eq_div_iff (ne_of_gt hden_pos)]
    have : (1 - θ) * (C4 - 1 / 2) = (C4 - 1 / 2) - θ * (C4 - 1 / 2) := by ring
    rw [this, hθm]; ring
  have hd2vw : d2vw = -d1vw := by linarith only [hdorth]
  have hDt_expand : Dt = c₂ * (Dv + Dw) - 4 * s₂ * d1vw := by
    simp only [Dt, c₂, s₂, Dv, Dw]
    rw [hdeqv, hdeqw, hd2vw]; ring
  have hD_quad :
      c₁ * (d1v + 2 * d1vw + d1w) + c₂' * (d2v + 2 * d2vw + d2w) =
        C4 * (Dv + Dw) - 4 * s₄ * d1vw := by
    simp only [C4, s₄, Dv, Dw]
    rw [hdeqv, hdeqw, hd2vw]; ring
  set B : ℝ := 4 * P2 * s₄ - L₀ * s₂
  have hd_cs : (2 * d1vw) ^ 2 ≤ Dv * Dw := by
    have : Dv * Dw = 4 * (d1v * d1w) := by simp only [Dv, Dw]; rw [hdeqv, hdeqw]; ring
    nlinarith only [this, hdcs₁]
  have hcross_bound :
      -((5 / 13 : ℝ) * B ^ 2 / P2 * Dv) - (13 / 5 : ℝ) * P2 * Dw ≤ -4 * B * d1vw := by
    have hq := cs_quadratic_nonneg (a := (13 / 5 : ℝ) * P2) (b := -B)
      (by positivity) hDv hDw hd_cs
    have hsim : (-B) ^ 2 / ((13 / 5 : ℝ) * P2) * Dv = (5 / 13 : ℝ) * B ^ 2 / P2 * Dv := by
      field_simp [ne_of_gt hP2]
    have hmid : 2 * (-B) * (2 * d1vw) = -4 * B * d1vw := by ring
    linarith only [hq, hsim, hmid]
  have hDt_le : Dt ≤ (7 / 5 : ℝ) * (Dv + Dw) := by
    have h1 : 0 ≤ d1v + 2 * d1vw + d1w := by
      have := cs_quadratic_nonneg (a := 1) (b := 1) zero_lt_one hd1v hd1w hdcs₁
      linarith only [this]
    have hsinv : s⁻¹ ≤ s := by
      have h1' : 0 ≤ (s - 1) * (s + 1) / s :=
        div_nonneg (mul_nonneg (by linarith only [hs1]) (by linarith only [hs1])) (le_of_lt hs_pos)
      have h2' : s - s⁻¹ = (s - 1) * (s + 1) / s := by field_simp [hs_ne]; ring
      linarith only [h1', h2']
    have h3 : Dt ≤ s * ((d1v + 2 * d1vw + d1w) + (d2v + 2 * d2vw + d2w)) := by
      simp only [Dt]; nlinarith only [h1, hsinv]
    have h4 : (d1v + 2 * d1vw + d1w) + (d2v + 2 * d2vw + d2w) = Dv + Dw := by
      simp only [Dv, Dw]; rw [hd2vw]; ring
    rw [h4] at h3
    nlinarith only [h3, hs_le, hDv, hDw]
  set Δv : ℝ := Rv + 4 * P2 * Dv + mv - L₀ * Dv
  have hΔv : 0 ≤ Δv := by simp only [Δv, Rv, Dv, P2]; linarith only [hQ₀v]
  have hRv_eq : Rv = Δv + (L₀ - 4 * P2) * Dv - mv := by simp only [Δv]; ring
  set t : ℝ := c₂ - 1
  set x : ℝ := L₀ / P2 - 5
  have ht0 : 0 ≤ t := by simp only [t]; linarith only [hc₂_ge1]
  have ht1 : t ≤ 2 / 35 := by simp only [t]; linarith only [hc₂_le]
  have hx0 : 0 ≤ x := by
    simp only [x]
    rw [sub_nonneg, le_div_iff₀ hP2]
    linarith only [hL₀_ge]
  have hx1 : x ≤ 1 / 3 := by
    simp only [x]
    rw [sub_le_iff_le_add, div_le_iff₀ hP2]
    linarith only [hL₀_le]
  have hL₀_eq : L₀ = (5 + x) * P2 := by
    simp only [x]; field_simp [ne_of_gt hP2]; ring
  have hc₂_eq : c₂ = 1 + t := by simp only [t]; ring
  have hinv_le : (C4 - 1 / 2)⁻¹ ≤ 2 - 10 * t := by
    have h2m : 0 < 2 - 10 * t := by linarith only [ht1]
    rw [inv_le_iff_one_le_mul₀ hden_pos]
    have hC4t : C4 - 1 / 2 = 1 / 2 + 4 * t + 2 * t ^ 2 := by rw [hC4_eq, hc₂_eq]; ring
    rw [hC4t]
    have hmul : (1 / 2 + 4 * t + 2 * t ^ 2) * (2 - 10 * t) - 1 =
        t * (3 - 36 * t - 20 * t ^ 2) := by ring
    have hpos : 0 ≤ t * (3 - 36 * t - 20 * t ^ 2) := by nlinarith only [ht0, ht1]
    linarith only [hmul, hpos]
  have hV_main :
      (1 / 4 : ℝ) * P2 * t * Dv ≤
        θ * Rv + (4 * P2 * C4 - L₀ * c₂) * Dv + mv - (5 / 13 : ℝ) * B ^ 2 / P2 * Dv := by
    have hsplit :
        θ * Rv + (4 * P2 * C4 - L₀ * c₂) * Dv + mv =
          θ * Δv + (1 - θ) * (mv - P2 * Dv) +
            (4 * P2 * (C4 - 1) - L₀ * (c₂ - 1) - (1 - θ) * (L₀ - 5 * P2)) * Dv := by
      rw [hRv_eq]; ring
    have h1 : 0 ≤ θ * Δv := mul_nonneg (le_of_lt hθ_pos) hΔv
    have h2 : 0 ≤ (1 - θ) * (mv - P2 * Dv) :=
      mul_nonneg (by linarith only [hθ_le1]) (by simp only [Dv, P2]; linarith only [hmv])
    have hC4m1 : C4 - 1 = 2 * t * (2 + t) := by rw [hC4_eq, hc₂_eq]; ring
    have hB_sq : B ^ 2 / P2 = t * (2 + t) * (3 + 8 * t - x) ^ 2 * P2 := by
      have hB_eq : B = s₂ * ((3 + 8 * t - x) * P2) := by
        simp only [B, hs₄_eq, hL₀_eq, hc₂_eq]; ring
      have hs2t : s₂ ^ 2 = t * (2 + t) := by rw [hs₂_sq, hc₂_eq]; ring
      rw [hB_eq, mul_pow, mul_pow, hs2t]
      field_simp [ne_of_gt hP2]
    have h1mθ_le : (1 - θ) * (L₀ - 5 * P2) ≤ 3 * t * (2 + t) * (2 - 10 * t) * x * P2 := by
      have hL5 : L₀ - 5 * P2 = x * P2 := by rw [hL₀_eq]; ring
      rw [h1mθ, hC4m1, hL5]
      have hfac : (3 / 2 : ℝ) / (C4 - 1 / 2) ≤ (3 / 2 : ℝ) * (2 - 10 * t) := by
        rw [div_eq_mul_inv]; nlinarith only [hinv_le]
      have hpos : 0 ≤ 2 * t * (2 + t) * (x * P2) := by positivity
      have heq1 : 2 * t * (2 + t) * ((3 / 2 : ℝ) / (C4 - 1 / 2)) * (x * P2) =
          (2 * t * (2 + t) * (x * P2)) * ((3 / 2 : ℝ) / (C4 - 1 / 2)) := by ring
      have heq2 : 3 * t * (2 + t) * (2 - 10 * t) * x * P2 =
          (2 * t * (2 + t) * (x * P2)) * ((3 / 2 : ℝ) * (2 - 10 * t)) := by ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_left hfac hpos
    have hpoly := buckling_poly_bound ht0 ht1 hx0 hx1
    have hcoeff_ge :
        (1 / 4 : ℝ) * P2 * t ≤
          4 * P2 * (C4 - 1) - L₀ * (c₂ - 1) - (1 - θ) * (L₀ - 5 * P2) -
            (5 / 13 : ℝ) * (B ^ 2 / P2) := by
      have hcalc :
          4 * P2 * (C4 - 1) - L₀ * (c₂ - 1) - 3 * t * (2 + t) * (2 - 10 * t) * x * P2 -
            (5 / 13 : ℝ) * (B ^ 2 / P2) =
          (8 * (2 + t) - (5 + x) - 3 * (2 + t) * (2 - 10 * t) * x -
            (5 / 13 : ℝ) * (2 + t) * (3 + 8 * t - x) ^ 2) * P2 * t := by
        rw [hC4m1, hL₀_eq, hB_sq]; simp only [t]; ring
      have htp : 0 ≤ P2 * t := mul_nonneg (le_of_lt hP2) ht0
      nlinarith only [h1mθ_le, hpoly, hcalc, htp]
    have hsub : (5 / 13 : ℝ) * B ^ 2 / P2 * Dv = (5 / 13 : ℝ) * (B ^ 2 / P2) * Dv := by ring
    rw [hsplit, hsub]
    nlinarith only [h1, h2, hcoeff_ge, hDv]
  have hW_main :
      (1 / 4 : ℝ) * P2 * t * Dw ≤
        (1 / 2 : ℝ) * Rw + (4 * P2 * C4 - L₀ * c₂) * Dw + mw - (13 / 5 : ℝ) * P2 * Dw := by
    have h4C4 : 4 * P2 * C4 - L₀ * c₂ ≥ -(4 / 3 : ℝ) * P2 := by
      have h1 : 4 * P2 * C4 - L₀ * c₂ =
          4 * P2 * (C4 - 1) - L₀ * (c₂ - 1) + (4 * P2 - L₀) := by ring
      have hC4m1 : C4 - 1 = 2 * t * (2 + t) := by rw [hC4_eq, hc₂_eq]; ring
      have h2 : 0 ≤ 4 * P2 * (C4 - 1) - L₀ * (c₂ - 1) := by
        rw [hC4m1]
        have heq : 4 * P2 * (2 * t * (2 + t)) - L₀ * (c₂ - 1) =
            t * (8 * (2 + t) * P2 - L₀) := by simp only [t]; ring
        rw [heq]
        have hpos : 0 ≤ 8 * (2 + t) * P2 - L₀ := by nlinarith only [ht0, hP2, hL₀_le]
        exact mul_nonneg ht0 hpos
      linarith only [h1, h2, hL₀_le]
    have h1 : 3 * P2 * Dw ≤ (1 / 2 : ℝ) * Rw := by simp only [Dw, Rw, P2]; linarith only [hgapw]
    have h2 : (1 / 4 : ℝ) * P2 * t ≤ (1 / 15 : ℝ) * P2 := by nlinarith only [ht1, hP2]
    have hmw' : P2 * Dw ≤ mw := by simp only [Dw, P2]; exact hmw
    nlinarith only [h1, h2, h4C4, hmw', hDw]
  have hDt_bound : (1 / 6 : ℝ) * P2 * t * Dt ≤ (1 / 4 : ℝ) * P2 * t * (Dv + Dw) := by
    have htp : 0 ≤ P2 * t := mul_nonneg (le_of_lt hP2) ht0
    nlinarith only [hDt_le, htp, hDv, hDw]
  have hhm' : θ * Rv + (1 / 2 : ℝ) * Rw ≤
      c₁ * (r1v + 2 * r1vw + r1w) + c₂' * (r2v + 2 * r2vw + r2w) := hhm
  have htotal :
      c₁ * (r1v + 2 * r1vw + r1w) + c₂' * (r2v + 2 * r2vw + r2w) +
        4 * P2 * (c₁ * (d1v + 2 * d1vw + d1w) + c₂' * (d2v + 2 * d2vw + d2w)) +
        (mv + mw) - L₀ * Dt ≥
      (θ * Rv + (4 * P2 * C4 - L₀ * c₂) * Dv + mv - (5 / 13 : ℝ) * B ^ 2 / P2 * Dv) +
      ((1 / 2 : ℝ) * Rw + (4 * P2 * C4 - L₀ * c₂) * Dw + mw - (13 / 5 : ℝ) * P2 * Dw) := by
    rw [hD_quad, hDt_expand]
    have hre :
        4 * P2 * (C4 * (Dv + Dw) - 4 * s₄ * d1vw) - L₀ * (c₂ * (Dv + Dw) - 4 * s₂ * d1vw) =
          (4 * P2 * C4 - L₀ * c₂) * Dv + (4 * P2 * C4 - L₀ * c₂) * Dw + (-4 * B * d1vw) := by
      simp only [B]; ring
    linarith only [hhm', hre, hcross_bound]
  linarith only [htotal, hV_main, hW_main, hDt_bound]

lemma cuboid3d_bernstein_P1 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    let t := 1 - s
    let c₁ := t ^ 2
    let φ : ℝ := 6 / 25
    let A := 4 * (c₁ - 2 * φ)
    let rN := s ^ 3 * (2 - s) ^ 3
    let uN := s ^ 2 * (3 - s)
    let t2B := 4 * (rN + 3 * (1 - φ) ^ 2 * c₁) -
      (17 / 3 : ℝ) * ((1 + 2 * φ) * c₁ - φ * (2 + φ)) * c₁
    let t2C := -(17 / 3 : ℝ) * (1 + 2 * φ) * rN
    0 ≤ t * A * uN ^ 2 + t2B * uN + t * t2C := by
  intro t c₁ φ A rN uN t2B t2C
  set u : ℝ := 2 * s
  have hu0 : 0 ≤ u := by simp only [u]; linarith
  have hu1 : 0 ≤ 1 - u := by simp only [u]; linarith
  have hfac :
      t * A * uN ^ 2 + t2B * uN + t * t2C =
        s ^ 2 *
          ((2983 / 625 : ℝ) * (1 - u) ^ 5 +
           (37159 / 3750 : ℝ) * u * (1 - u) ^ 4 +
           (18251 / 3750 : ℝ) * u ^ 2 * (1 - u) ^ 3 +
           (909 / 1250 : ℝ) * u ^ 3 * (1 - u) ^ 2 +
           (4286 / 1875 : ℝ) * u ^ 4 * (1 - u) +
           (506 / 375 : ℝ) * u ^ 5) := by
    simp only [t, c₁, φ, A, rN, uN, t2B, t2C, u]
    ring
  rw [hfac]
  positivity

lemma cuboid3d_bernstein_P2 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    let t := 1 - s
    let c₁ := t ^ 2
    let φ : ℝ := 6 / 25
    let A := 4 * (c₁ - 2 * φ)
    let rN := s ^ 3 * (2 - s) ^ 3
    let t2B := 4 * (rN + 3 * (1 - φ) ^ 2 * c₁) -
      (17 / 3 : ℝ) * ((1 + 2 * φ) * c₁ - φ * (2 + φ)) * c₁
    let t2C := -(17 / 3 : ℝ) * (1 + 2 * φ) * rN
    0 ≤ (6 / 5 : ℝ) ^ 2 * c₁ * A + (6 / 5 : ℝ) * t2B + t2C := by
  intro t c₁ φ A rN t2B t2C
  set u : ℝ := 2 * s
  have hu0 : 0 ≤ u := by simp only [u]; linarith
  have hu1 : 0 ≤ 1 - u := by simp only [u]; linarith
  have hfac :
      (6 / 5 : ℝ) ^ 2 * c₁ * A + (6 / 5 : ℝ) * t2B + t2C =
        (15326 / 3125 : ℝ) * (1 - u) ^ 6 +
        (18016 / 625 : ℝ) * u * (1 - u) ^ 5 +
        (207529 / 3125 : ℝ) * u ^ 2 * (1 - u) ^ 4 +
        (694058 / 9375 : ℝ) * u ^ 3 * (1 - u) ^ 3 +
        (1018877 / 25000 : ℝ) * u ^ 4 * (1 - u) ^ 2 +
        (483707 / 50000 : ℝ) * u ^ 5 * (1 - u) +
        (103991 / 200000 : ℝ) * u ^ 6 := by
    simp only [t, c₁, φ, A, rN, t2B, t2C, u]
    ring
  rw [hfac]
  positivity

lemma cuboid3d_bernstein_P3 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    let t := 1 - s
    let c₁ := t ^ 2
    let φ : ℝ := 6 / 25
    let A := 4 * (c₁ - 2 * φ)
    let rN := s ^ 3 * (2 - s) ^ 3
    let uN := s ^ 2 * (3 - s)
    let t2B := 4 * (rN + 3 * (1 - φ) ^ 2 * c₁) -
      (17 / 3 : ℝ) * ((1 + 2 * φ) * c₁ - φ * (2 + φ)) * c₁
    0 ≤ 2 * t * A * uN + t2B := by
  intro t c₁ φ A rN uN t2B
  set u : ℝ := 2 * s
  have hu0 : 0 ≤ u := by simp only [u]; linarith
  have hu1 : 0 ≤ 1 - u := by simp only [u]; linarith
  have hfac :
      2 * t * A * uN + t2B =
        (2983 / 1875 : ℝ) * (1 - u) ^ 6 +
        (6128 / 375 : ℝ) * u * (1 - u) ^ 5 +
        (190789 / 3750 : ℝ) * u ^ 2 * (1 - u) ^ 4 +
        (270101 / 3750 : ℝ) * u ^ 3 * (1 - u) ^ 3 +
        (1578107 / 30000 : ℝ) * u ^ 4 * (1 - u) ^ 2 +
        (295853 / 15000 : ℝ) * u ^ 5 * (1 - u) +
        (46241 / 15000 : ℝ) * u ^ 6 := by
    simp only [t, c₁, φ, A, rN, uN, t2B, u]
    ring
  rw [hfac]
  positivity

lemma cuboid3d_cmin_ge_quarter {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hprod : c₁ * c₂ * c₃ = 1) (hsum : c₁ + c₂ + c₃ ≤ 21 / 5) :
    (1 / 4 : ℝ) ≤ c₁ := by
  by_contra hlt
  push Not at hlt
  set t : ℝ := Real.sqrt c₁
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hc₁
  have ht_sq : t ^ 2 = c₁ := Real.sq_sqrt (le_of_lt hc₁)
  have ht_lt : t < 1 / 2 := by nlinarith only [ht_pos, ht_sq, hlt]
  have hc23 : c₂ * c₃ = (t ^ 2)⁻¹ := by
    rw [ht_sq]
    have h1 : c₁ * (c₂ * c₃) = 1 := by linarith only [hprod]
    field_simp [ne_of_gt hc₁]
    linarith only [h1]
  have ham : 2 / t ≤ c₂ + c₃ := by
    have hsq : (2 / t) ^ 2 ≤ (c₂ + c₃) ^ 2 := by
      have h1 : (c₂ + c₃) ^ 2 = (c₂ - c₃) ^ 2 + 4 * (c₂ * c₃) := by ring
      have h2 : (2 / t) ^ 2 = 4 * (t ^ 2)⁻¹ := by field_simp [ne_of_gt ht_pos]; ring
      rw [h1, hc23, h2]
      nlinarith only [sq_nonneg (c₂ - c₃)]
    have hpos : 0 < 2 / t := div_pos (by norm_num) ht_pos
    have hpos2 : 0 < c₂ + c₃ := by linarith only [hc₂, hc₃]
    nlinarith only [hsq, hpos, hpos2]
  have hlow : (17 / 4 : ℝ) < t ^ 2 + 2 / t := by
    have hid : t ^ 2 + 2 / t - 17 / 4 = (1 / 2 - t) * (4 - t / 2 - t ^ 2) / t := by
      field_simp [ne_of_gt ht_pos]; ring
    have hpos : 0 < (1 / 2 - t) * (4 - t / 2 - t ^ 2) / t := by
      apply div_pos _ ht_pos
      apply mul_pos (by linarith only [ht_lt]) (by nlinarith only [ht_pos, ht_lt])
    linarith only [hid, hpos]
  linarith only [ht_sq, ham, hlow, hsum]

lemma cuboid3d_regime2_caseB_one {a b c : ℝ}
    (ha_ge : (1 / 4 : ℝ) ≤ a) (ha_lt : a < 1) (hb_gt : 1 < b) (hc_gt : 1 < c)
    (habc : a * b * c = 1) (hsum : a + b + c ≤ 21 / 5) :
    let φ : ℝ := 6 / 25
    let u := a + b + c - 3
    let v := a * b + b * c + c * a - 3
    (17 / 3 : ℝ) * ((1 + 2 * φ) * v - φ * (2 + φ) * u) ≤
      4 * u * (v - 2 * φ * u + 3 * (1 - φ) ^ 2) := by
  intro φ u v
  have ha_pos : 0 < a := by linarith only [ha_ge]
  have hu_le : u ≤ 6 / 5 := by simp only [u]; linarith only [hsum]
  set t : ℝ := Real.sqrt a
  set s : ℝ := 1 - t
  have ht_pos : 0 < t := Real.sqrt_pos.mpr ha_pos
  have ht_sq : t ^ 2 = a := Real.sq_sqrt (le_of_lt ha_pos)
  have ht_ge : (1 / 2 : ℝ) ≤ t := by nlinarith only [ht_pos, ht_sq, ha_ge]
  have ht_lt : t < 1 := by nlinarith only [ht_pos, ht_sq, ha_lt]
  have hs0 : 0 ≤ s := by simp only [s]; linarith only [ht_lt]
  have hs1 : s ≤ 1 / 2 := by simp only [s]; linarith only [ht_ge]
  have ht_eq : t = 1 - s := by simp only [s]; ring
  have hbc : b * c = a⁻¹ := by
    have h1 : a * (b * c) = 1 := by linarith only [habc]
    field_simp [ne_of_gt ha_pos]
    linarith only [h1]
  have hv_eq : v = a * u + (1 - a) ^ 3 / a := by
    have hs2 : a * b + b * c + c * a = a * (b + c) + b * c := by ring
    have hbc_sum : b + c = u + 3 - a := by simp only [u]; ring
    simp only [v]
    rw [hs2, hbc_sum, hbc]
    field_simp [ne_of_gt ha_pos]
    ring
  have hu_ge_umin : (1 - t) ^ 2 * (2 + t) / t ≤ u := by
    have hbc' : b * c = (t ^ 2)⁻¹ := by rw [ht_sq]; exact hbc
    have ham : 2 / t ≤ b + c := by
      have h1 : (b + c) ^ 2 = (b - c) ^ 2 + 4 * (b * c) := by ring
      have h2 : (2 / t) ^ 2 = 4 * (t ^ 2)⁻¹ := by field_simp [ne_of_gt ht_pos]; ring
      have hsq : (2 / t) ^ 2 ≤ (b + c) ^ 2 := by rw [h1, hbc', h2]; nlinarith only [sq_nonneg (b - c)]
      have hpos1 : 0 < 2 / t := div_pos (by norm_num) ht_pos
      have hpos2 : 0 < b + c := by linarith only [hb_gt, hc_gt]
      nlinarith only [hsq, hpos1, hpos2]
    have heq : t ^ 2 + 2 / t - 3 = (1 - t) ^ 2 * (2 + t) / t := by
      field_simp [ne_of_gt ht_pos]; ring
    simp only [u]; linarith only [ht_sq, ham, heq]
  set umin : ℝ := (1 - t) ^ 2 * (2 + t) / t
  set r : ℝ := (1 - a) ^ 3 / a
  set A : ℝ := 4 * (a - 2 * φ)
  set B : ℝ := 4 * (r + 3 * (1 - φ) ^ 2) - (17 / 3 : ℝ) * ((1 + 2 * φ) * a - φ * (2 + φ))
  set C : ℝ := -(17 / 3 : ℝ) * (1 + 2 * φ) * r
  have hquad :
      4 * u * (v - 2 * φ * u + 3 * (1 - φ) ^ 2) -
        (17 / 3 : ℝ) * ((1 + 2 * φ) * v - φ * (2 + φ) * u) =
      A * u ^ 2 + B * u + C := by
    rw [hv_eq]; simp only [A, B, C, r]; ring
  rw [← sub_nonneg, hquad]
  have h1s : 1 - s ≠ 0 := by linarith only [hs1]
  have hP1 : 0 ≤ A * umin ^ 2 + B * umin + C := by
    have hp := cuboid3d_bernstein_P1 hs0 hs1
    have hmul :
        t ^ 3 * (A * umin ^ 2 + B * umin + C) =
          (1 - s) * (4 * ((1 - s) ^ 2 - 2 * φ)) * (s ^ 2 * (3 - s)) ^ 2 +
          (4 * (s ^ 3 * (2 - s) ^ 3 + 3 * (1 - φ) ^ 2 * (1 - s) ^ 2) -
            (17 / 3 : ℝ) * ((1 + 2 * φ) * (1 - s) ^ 2 - φ * (2 + φ)) * (1 - s) ^ 2) *
            (s ^ 2 * (3 - s)) +
          (1 - s) * (-(17 / 3 : ℝ) * (1 + 2 * φ) * (s ^ 3 * (2 - s) ^ 3)) := by
      simp only [A, B, C, umin, r]
      rw [← ht_sq, ht_eq]
      field_simp [h1s]
      ring
    have hpos3 : 0 < t ^ 3 := pow_pos ht_pos 3
    nlinarith only [hp, hmul, hpos3]
  have hP2 : 0 ≤ A * (6 / 5 : ℝ) ^ 2 + B * (6 / 5 : ℝ) + C := by
    have hp := cuboid3d_bernstein_P2 hs0 hs1
    have hmul :
        t ^ 2 * (A * (6 / 5 : ℝ) ^ 2 + B * (6 / 5 : ℝ) + C) =
          (6 / 5 : ℝ) ^ 2 * (1 - s) ^ 2 * (4 * ((1 - s) ^ 2 - 2 * φ)) +
          (6 / 5 : ℝ) *
            (4 * (s ^ 3 * (2 - s) ^ 3 + 3 * (1 - φ) ^ 2 * (1 - s) ^ 2) -
              (17 / 3 : ℝ) * ((1 + 2 * φ) * (1 - s) ^ 2 - φ * (2 + φ)) * (1 - s) ^ 2) +
          (-(17 / 3 : ℝ) * (1 + 2 * φ) * (s ^ 3 * (2 - s) ^ 3)) := by
      simp only [A, B, C, r]
      rw [← ht_sq, ht_eq]
      field_simp [h1s]
      ring
    have hpos2 : 0 < t ^ 2 := pow_pos ht_pos 2
    nlinarith only [hp, hmul, hpos2]
  have hP3 : 0 ≤ 2 * A * umin + B := by
    have hp := cuboid3d_bernstein_P3 hs0 hs1
    have hmul :
        t ^ 2 * (2 * A * umin + B) =
          2 * (1 - s) * (4 * ((1 - s) ^ 2 - 2 * φ)) * (s ^ 2 * (3 - s)) +
          (4 * (s ^ 3 * (2 - s) ^ 3 + 3 * (1 - φ) ^ 2 * (1 - s) ^ 2) -
            (17 / 3 : ℝ) * ((1 + 2 * φ) * (1 - s) ^ 2 - φ * (2 + φ)) * (1 - s) ^ 2) := by
      simp only [A, B, umin, r]
      rw [← ht_sq, ht_eq]
      field_simp [h1s]
      ring
    have hpos2 : 0 < t ^ 2 := pow_pos ht_pos 2
    nlinarith only [hp, hmul, hpos2]
  by_cases hA : A ≤ 0
  · by_cases heq_end : umin = 6 / 5
    · have : u = umin := by linarith only [hu_ge_umin, hu_le, heq_end]
      rw [this]; exact hP1
    · have hdiff : 0 < 6 / 5 - umin :=
        lt_of_le_of_ne (by linarith only [hu_ge_umin, hu_le]) (by intro h; apply heq_end; linarith only [h])
      have hconc :
          (6 / 5 - umin) * (A * u ^ 2 + B * u + C) =
            (6 / 5 - u) * (A * umin ^ 2 + B * umin + C) +
            (u - umin) * (A * (6 / 5 : ℝ) ^ 2 + B * (6 / 5 : ℝ) + C) +
            (-A) * (6 / 5 - umin) * (6 / 5 - u) * (u - umin) := by
        ring
      have h1 : 0 ≤ (6 / 5 - u) * (A * umin ^ 2 + B * umin + C) :=
        mul_nonneg (by linarith only [hu_le]) hP1
      have h2 : 0 ≤ (u - umin) * (A * (6 / 5 : ℝ) ^ 2 + B * (6 / 5 : ℝ) + C) :=
        mul_nonneg (by linarith only [hu_ge_umin]) hP2
      have h3 : 0 ≤ (-A) * (6 / 5 - umin) * (6 / 5 - u) * (u - umin) := by
        have hA' : 0 ≤ -A := by linarith only [hA]
        have h1' : 0 ≤ 6 / 5 - umin := le_of_lt hdiff
        have h2' : 0 ≤ 6 / 5 - u := by linarith only [hu_le]
        have h3' : 0 ≤ u - umin := by linarith only [hu_ge_umin]
        positivity
      nlinarith only [hconc, h1, h2, h3, hdiff]
  · push Not at hA
    have hstep :
        A * u ^ 2 + B * u + C =
          (A * umin ^ 2 + B * umin + C) +
          (u - umin) * (2 * A * umin + B) +
          A * (u - umin) ^ 2 := by
      ring
    rw [hstep]
    have h1 : 0 ≤ (u - umin) * (2 * A * umin + B) := mul_nonneg (by linarith only [hu_ge_umin]) hP3
    have h2 : 0 ≤ A * (u - umin) ^ 2 := mul_nonneg (le_of_lt hA) (sq_nonneg _)
    linarith only [hP1, h1, h2]

lemma cuboid3d_regime2_thetaP_bound {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hprod : c₁ * c₂ * c₃ = 1) (hsum : c₁ + c₂ + c₃ ≤ 21 / 5) :
    let φ : ℝ := 6 / 25
    let u := c₁ + c₂ + c₃ - 3
    let v := c₁ * c₂ + c₂ * c₃ + c₃ * c₁ - 3
    (17 / 3 : ℝ) * ((1 + 2 * φ) * v - φ * (2 + φ) * u) ≤
      4 * u * (v - 2 * φ * u + 3 * (1 - φ) ^ 2) := by
  intro φ u v
  have hc₁_ge : (1 / 4 : ℝ) ≤ c₁ := cuboid3d_cmin_ge_quarter hc₁ hc₂ hc₃ hprod hsum
  have hc₂_ge : (1 / 4 : ℝ) ≤ c₂ := cuboid3d_cmin_ge_quarter hc₂ hc₃ hc₁ (by linarith) (by linarith)
  have hc₃_ge : (1 / 4 : ℝ) ≤ c₃ := cuboid3d_cmin_ge_quarter hc₃ hc₁ hc₂ (by linarith) (by linarith)
  have hu_ge : 0 ≤ u := by
    have := am_gm_three_of_prod_one hc₁ hc₂ hc₃ hprod
    simp only [u]; linarith only [this]
  have hu_le : u ≤ 6 / 5 := by simp only [u]; linarith only [hsum]
  by_cases hvu : v ≤ u
  · have hlin :
        4 * u * (v - 2 * φ * u + 3 * (1 - φ) ^ 2) -
          (17 / 3 : ℝ) * ((1 + 2 * φ) * v - φ * (2 + φ) * u) =
        ((17 / 3 : ℝ) * (1 + 2 * φ) - 4 * u) * (u - v) +
          u * ((4 * (3 * (1 - φ) ^ 2) - (17 / 3 : ℝ) * (1 - φ ^ 2)) + 4 * (1 - 2 * φ) * u) := by
      ring
    have h1 : 0 ≤ ((17 / 3 : ℝ) * (1 + 2 * φ) - 4 * u) * (u - v) := by
      apply mul_nonneg _ (by linarith only [hvu])
      simp only [φ]; linarith only [hu_le]
    have h2 : 0 ≤ u * ((4 * (3 * (1 - φ) ^ 2) - (17 / 3 : ℝ) * (1 - φ ^ 2)) +
        4 * (1 - 2 * φ) * u) := by
      apply mul_nonneg hu_ge
      simp only [φ]; linarith only [hu_ge]
    linarith only [hlin, h1, h2]
  · push Not at hvu
    have hvu_id : v - u = -(c₁ - 1) * (c₂ - 1) * (c₃ - 1) := by
      simp only [v, u]; nlinarith only [hprod]
    have hprod_lt1_contra : ¬ (c₁ < 1 ∧ c₂ < 1 ∧ c₃ < 1) := by
      rintro ⟨h1, h2, h3⟩
      have h12 : c₁ * c₂ < 1 := by nlinarith only [hc₁, hc₂, h1, h2]
      have : c₁ * c₂ * c₃ < 1 := by nlinarith only [hc₁, hc₂, hc₃, h12, h3]
      linarith only [this, hprod]
    have hprod_ge1_contra : ¬ (1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ c₃) := by
      rintro ⟨h1, h2, h3⟩
      have : 0 ≤ (c₁ - 1) * (c₂ - 1) * (c₃ - 1) := by
        have a1 : 0 ≤ c₁ - 1 := by linarith only [h1]
        have a2 : 0 ≤ c₂ - 1 := by linarith only [h2]
        have a3 : 0 ≤ c₃ - 1 := by linarith only [h3]
        positivity
      linarith only [this, hvu_id, hvu]
    have hne1 : c₁ ≠ 1 ∧ c₂ ≠ 1 ∧ c₃ ≠ 1 := by
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> rw [h] at hvu_id <;> linarith only [hvu_id, hvu]
    by_cases h1 : c₁ < 1
    · by_cases h2 : c₂ < 1
      · by_cases h3 : c₃ < 1
        · exact absurd ⟨h1, h2, h3⟩ hprod_lt1_contra
        · have h3' : 1 < c₃ := lt_of_le_of_ne (not_lt.mp h3) hne1.2.2.symm
          have hpos : 0 < (1 - c₁) * (1 - c₂) * (c₃ - 1) := by
            have a1 : 0 < 1 - c₁ := by linarith only [h1]
            have a2 : 0 < 1 - c₂ := by linarith only [h2]
            have a3 : 0 < c₃ - 1 := by linarith only [h3']
            positivity
          have : -(c₁ - 1) * (c₂ - 1) * (c₃ - 1) = -((1 - c₁) * (1 - c₂) * (c₃ - 1)) := by ring
          linarith only [hpos, this, hvu_id, hvu]
      · have h2' : 1 < c₂ := lt_of_le_of_ne (not_lt.mp h2) hne1.2.1.symm
        by_cases h3 : c₃ < 1
        · have hpos : 0 < (1 - c₁) * (c₂ - 1) * (1 - c₃) := by
            have a1 : 0 < 1 - c₁ := by linarith only [h1]
            have a2 : 0 < c₂ - 1 := by linarith only [h2']
            have a3 : 0 < 1 - c₃ := by linarith only [h3]
            positivity
          have : -(c₁ - 1) * (c₂ - 1) * (c₃ - 1) = -((1 - c₁) * (c₂ - 1) * (1 - c₃)) := by ring
          linarith only [hpos, this, hvu_id, hvu]
        · have h3' : 1 < c₃ := lt_of_le_of_ne (not_lt.mp h3) hne1.2.2.symm
          exact cuboid3d_regime2_caseB_one hc₁_ge h1 h2' h3' hprod hsum
    · have h1' : 1 < c₁ := lt_of_le_of_ne (not_lt.mp h1) hne1.1.symm
      by_cases h2 : c₂ < 1
      · by_cases h3 : c₃ < 1
        · have hpos : 0 < (c₁ - 1) * (1 - c₂) * (1 - c₃) := by
            have a1 : 0 < c₁ - 1 := by linarith only [h1']
            have a2 : 0 < 1 - c₂ := by linarith only [h2]
            have a3 : 0 < 1 - c₃ := by linarith only [h3]
            positivity
          have : -(c₁ - 1) * (c₂ - 1) * (c₃ - 1) = -((c₁ - 1) * (1 - c₂) * (1 - c₃)) := by ring
          linarith only [hpos, this, hvu_id, hvu]
        · have h3' : 1 < c₃ := lt_of_le_of_ne (not_lt.mp h3) hne1.2.2.symm
          have h := cuboid3d_regime2_caseB_one hc₂_ge h2 h3' h1' (by linarith only [hprod]) (by linarith only [hsum])
          have hu' : c₂ + c₃ + c₁ - 3 = u := by simp only [u]; ring
          have hv' : c₂ * c₃ + c₃ * c₁ + c₁ * c₂ - 3 = v := by simp only [v]; ring
          simpa only [hu', hv'] using h
      · have h2' : 1 < c₂ := lt_of_le_of_ne (not_lt.mp h2) hne1.2.1.symm
        by_cases h3 : c₃ < 1
        · have h := cuboid3d_regime2_caseB_one hc₃_ge h3 h1' h2' (by linarith only [hprod]) (by linarith only [hsum])
          have hu' : c₃ + c₁ + c₂ - 3 = u := by simp only [u]; ring
          have hv' : c₃ * c₁ + c₁ * c₂ + c₂ * c₃ - 3 = v := by simp only [v]; ring
          simpa only [hu', hv'] using h
        · exact absurd ⟨le_of_lt h1', le_of_lt h2', not_lt.mp h3⟩ hprod_ge1_contra

theorem cuboid3d_unit_vol_algebra
    (x₁ x₂ x₃ L₀ nv nw : ℝ)
    (pv pw pvw mv mw mvw : Fin 3 → ℝ)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hx₃ : 0 < x₃) (hxprod : x₁ * x₂ * x₃ = 1)
    (hL₀_le : L₀ ≤ (80 / 3 : ℝ) * Real.pi ^ 4)
    (hnv : 0 ≤ nv) (hnw : 0 ≤ nw)
    (hpv_nn : ∀ i, 0 ≤ pv i) (hpw_nn : ∀ i, 0 ≤ pw i)
    (hpcs : ∀ i, pvw i ^ 2 ≤ pv i * pw i)
    (hpeq : ∀ i, pv i = (∑ j : Fin 3, pv j) / 3)
    (hporth : ∑ i : Fin 3, pvw i = 0)
    (hmv_nn : ∀ i, 0 ≤ mv i) (hmw_nn : ∀ i, 0 ≤ mw i)
    (hmcs : ∀ i, mvw i ^ 2 ≤ mv i * mw i)
    (hmeq : ∀ i, mv i = (∑ j : Fin 3, mv j) / 3)
    (hmorth : ∑ i : Fin 3, mvw i = 0)
    (hQ₀v : L₀ * nv ≤ (∑ i : Fin 3, pv i) + (∑ i : Fin 3, mv i) + 21 * Real.pi ^ 4 * nv)
    (hgapw : 25 * Real.pi ^ 4 * nw ≤ ∑ i : Fin 3, pw i) :
    (L₀ + (5 / 6 : ℝ) * Real.pi ^ 4 * ((x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) / 3 - 1)) * (nv + nw) ≤
      (∑ i : Fin 3, (![x₁ ^ 2, x₂ ^ 2, x₃ ^ 2] : Fin 3 → ℝ) i * (pv i + 2 * pvw i + pw i)) +
      (∑ i : Fin 3, (![x₁⁻¹, x₂⁻¹, x₃⁻¹] : Fin 3 → ℝ) i * (mv i + 2 * mvw i + mw i)) +
      (5 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) + 2 * (x₁⁻¹ + x₂⁻¹ + x₃⁻¹)) * Real.pi ^ 4 * (nv + nw) := by
  set c : Fin 3 → ℝ := ![x₁ ^ 2, x₂ ^ 2, x₃ ^ 2]
  set m : Fin 3 → ℝ := ![x₁⁻¹, x₂⁻¹, x₃⁻¹]
  set cbar : ℝ := (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) / 3
  set P4 : ℝ := Real.pi ^ 4
  have hP4 : 0 < P4 := pow_pos Real.pi_pos 4
  set Pv : ℝ := ∑ i : Fin 3, pv i
  set Pw : ℝ := ∑ i : Fin 3, pw i
  set Mv : ℝ := ∑ i : Fin 3, mv i
  set Mw : ℝ := ∑ i : Fin 3, mw i
  have hPv_nn : 0 ≤ Pv := Finset.sum_nonneg fun i _ => hpv_nn i
  have hMv_nn : 0 ≤ Mv := Finset.sum_nonneg fun i _ => hmv_nn i
  set c₁ : ℝ := x₁ ^ 2
  set c₂ : ℝ := x₂ ^ 2
  set c₃ : ℝ := x₃ ^ 2
  have hc₁ : 0 < c₁ := pow_pos hx₁ 2
  have hc₂ : 0 < c₂ := pow_pos hx₂ 2
  have hc₃ : 0 < c₃ := pow_pos hx₃ 2
  have hcprod : c₁ * c₂ * c₃ = 1 := by
    have : c₁ * c₂ * c₃ = (x₁ * x₂ * x₃) ^ 2 := by simp only [c₁, c₂, c₃]; ring
    rw [this, hxprod]; norm_num
  have hc_pos : ∀ i : Fin 3, 0 < c i := by
    intro i
    fin_cases i
    · exact hc₁
    · exact hc₂
    · exact hc₃
  have hm_pos : ∀ i : Fin 3, 0 < m i := by
    intro i
    fin_cases i
    · exact inv_pos.mpr hx₁
    · exact inv_pos.mpr hx₂
    · exact inv_pos.mpr hx₃
  have hxsum_ge3 : 3 ≤ x₁ + x₂ + x₃ := am_gm_three_of_prod_one hx₁ hx₂ hx₃ hxprod
  have hcbar_ge1 : 1 ≤ cbar := by
    have h1 : 0 ≤ (x₁ - 1) ^ 2 + (x₂ - 1) ^ 2 + (x₃ - 1) ^ 2 := by positivity
    simp only [cbar]; nlinarith only [h1, hxsum_ge3]
  set mbar : ℝ := (x₁⁻¹ + x₂⁻¹ + x₃⁻¹) / 3
  have hmbar_ge1 : 1 ≤ mbar := by
    have hmprod : x₁⁻¹ * x₂⁻¹ * x₃⁻¹ = 1 := by
      have : x₁⁻¹ * x₂⁻¹ * x₃⁻¹ = (x₁ * x₂ * x₃)⁻¹ := by ring
      rw [this, hxprod]; norm_num
    have := am_gm_three_of_prod_one (inv_pos.mpr hx₁) (inv_pos.mpr hx₂) (inv_pos.mpr hx₃) hmprod
    simp only [mbar]; linarith only [this]
  have hhmM := harmonic_mean_symmetry_gap m mv mw mvw 0 Mv
    hm_pos hmv_nn hmw_nn hmcs
    (fun i => by simpa [Fintype.card_fin] using hmeq i) hmorth
  simp only [zero_add, zero_mul, add_zero, sub_zero, Fintype.card_fin, Nat.cast_ofNat] at hhmM
  have hsum_minv : ∑ i : Fin 3, (m i)⁻¹ = x₁ + x₂ + x₃ := by
    simp [Fin.sum_univ_three, m]
  rw [hsum_minv] at hhmM
  set θM : ℝ := 3 / (x₁ + x₂ + x₃)
  have hθM_pos : 0 < θM := div_pos (by norm_num) (by linarith only [hxsum_ge3])
  have hθM_le1 : θM ≤ 1 := (div_le_one (by linarith only [hxsum_ge3])).mpr hxsum_ge3
  have h1mθM : 1 - θM ≤ (cbar - 1) / 2 := by
    have h1 : 1 - θM = (x₁ + x₂ + x₃ - 3) / (x₁ + x₂ + x₃) := by
      simp only [θM]; field_simp [show x₁ + x₂ + x₃ ≠ 0 by linarith only [hxsum_ge3]]
    have h2 : (x₁ + x₂ + x₃ - 3) / (x₁ + x₂ + x₃) ≤ (x₁ + x₂ + x₃ - 3) / 3 :=
      div_le_div_of_nonneg_left (by linarith only [hxsum_ge3]) (by norm_num) hxsum_ge3
    have h3 : (x₁ + x₂ + x₃ - 3) / 3 ≤ (cbar - 1) / 2 := by
      have : 0 ≤ (x₁ - 1) ^ 2 + (x₂ - 1) ^ 2 + (x₃ - 1) ^ 2 := by positivity
      simp only [cbar]; linarith only [this]
    linarith only [h1, h2, h3]
  set gb : ℝ := 15 * (cbar - 1) + 6 * (mbar - 1)
  have hgb_eq : 5 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) + 2 * (x₁⁻¹ + x₂⁻¹ + x₃⁻¹) = gb + 21 := by
    simp only [gb, cbar, mbar]; ring
  have hgb_ge15 : 15 * (cbar - 1) ≤ gb := by simp only [gb]; linarith only [hmbar_ge1]
  set Δv : ℝ := Pv + Mv + 21 * P4 * nv - L₀ * nv
  have hΔv : 0 ≤ Δv := by simp only [Δv, Pv, Mv, P4]; linarith only [hQ₀v]
  have hPMv : Pv + Mv = Δv + (L₀ - 21 * P4) * nv := by simp only [Δv]; ring
  by_cases hgb6 : 6 ≤ gb
  · have hhmP := harmonic_mean_symmetry_gap c pv pw pvw 0 Pv
      hc_pos hpv_nn hpw_nn hpcs
      (fun i => by simpa [Fintype.card_fin] using hpeq i) hporth
    simp only [zero_add, zero_mul, add_zero, sub_zero, Fintype.card_fin, Nat.cast_ofNat] at hhmP
    set θP : ℝ := 3 / ∑ i : Fin 3, (c i)⁻¹
    have hθP_pos : 0 < θP := div_pos (by norm_num)
      (Finset.sum_pos (fun i _ => inv_pos.mpr (hc_pos i)) Finset.univ_nonempty)
    set θ : ℝ := min θP θM
    have hθ_pos : 0 < θ := lt_min hθP_pos hθM_pos
    have hθ_le1 : θ ≤ 1 := le_trans (min_le_right _ _) hθM_le1
    have hPM_lb : θ * (Pv + Mv) ≤ θP * Pv + θM * Mv := by
      have h1 : θ * Pv ≤ θP * Pv := mul_le_mul_of_nonneg_right (min_le_left _ _) hPv_nn
      have h2 : θ * Mv ≤ θM * Mv := mul_le_mul_of_nonneg_right (min_le_right _ _) hMv_nn
      linarith only [h1, h2]
    have hV :
        (L₀ + (5 / 6 : ℝ) * P4 * (cbar - 1)) * nv ≤ θ * (Pv + Mv) + (gb + 21) * P4 * nv := by
      have h1 :
          θ * (Pv + Mv) + (gb + 21) * P4 * nv - L₀ * nv =
            θ * Δv + (gb * P4 - (1 - θ) * (L₀ - 21 * P4)) * nv := by
        rw [hPMv]; ring
      have h2 : 0 ≤ θ * Δv := mul_nonneg (le_of_lt hθ_pos) hΔv
      have h3 : (5 / 6 : ℝ) * P4 * (cbar - 1) ≤ gb * P4 - (1 - θ) * (L₀ - 21 * P4) := by
        by_cases hL21 : 21 * P4 ≤ L₀
        · have h1m_le1 : 1 - θ ≤ 1 := by linarith only [hθ_pos]
          have hsub_le : (1 - θ) * (L₀ - 21 * P4) ≤ (17 / 3 : ℝ) * P4 := by
            nlinarith only [h1m_le1, hθ_le1, hL₀_le, hL21]
          nlinarith only [hgb6, hgb_ge15, hsub_le, hP4]
        · have : (1 - θ) * (L₀ - 21 * P4) ≤ 0 := by nlinarith only [hθ_le1, hL21]
          nlinarith only [hgb_ge15, hP4, this, hcbar_ge1]
      nlinarith only [h1, h2, h3, hnv]
    have hW :
        (L₀ + (5 / 6 : ℝ) * P4 * (cbar - 1)) * nw ≤ (gb + 21) * P4 * nw := by
      have : L₀ + (5 / 6 : ℝ) * P4 * (cbar - 1) ≤ (gb + 21) * P4 := by
        nlinarith only [hL₀_le, hgb6, hgb_ge15, hP4]
      nlinarith only [this, hnw]
    have hhmP' : θP * Pv ≤ ∑ i : Fin 3, c i * (pv i + 2 * pvw i + pw i) := hhmP
    have hhmM' : θM * Mv ≤ ∑ i : Fin 3, m i * (mv i + 2 * mvw i + mw i) := hhmM
    have hgb_split : (gb + 21) * P4 * (nv + nw) = (gb + 21) * P4 * nv + (gb + 21) * P4 * nw := by ring
    rw [hgb_eq, hgb_split]
    linarith only [hhmP', hhmM', hPM_lb, hV, hW]
  · push Not at hgb6
    have hsum_le : c₁ + c₂ + c₃ ≤ 21 / 5 := by
      have h1 : 15 * (cbar - 1) ≤ 6 := by linarith only [hgb_ge15, hgb6]
      simp only [cbar, c₁, c₂, c₃] at h1 ⊢; linarith only [h1]
    have hc₁_ge : (1 / 4 : ℝ) ≤ c₁ := cuboid3d_cmin_ge_quarter hc₁ hc₂ hc₃ hcprod hsum_le
    have hc₂_ge : (1 / 4 : ℝ) ≤ c₂ := cuboid3d_cmin_ge_quarter hc₂ hc₃ hc₁ (by linarith) (by linarith)
    have hc₃_ge : (1 / 4 : ℝ) ≤ c₃ := cuboid3d_cmin_ge_quarter hc₃ hc₁ hc₂ (by linarith) (by linarith)
    set φ : ℝ := 6 / 25
    have hφc : ∀ i : Fin 3, φ < c i := by
      intro i
      fin_cases i
      · change φ < c₁; simp only [φ]; linarith only [hc₁_ge]
      · change φ < c₂; simp only [φ]; linarith only [hc₂_ge]
      · change φ < c₃; simp only [φ]; linarith only [hc₃_ge]
    have hhmP := harmonic_mean_symmetry_gap c pv pw pvw φ Pv
      hφc hpv_nn hpw_nn hpcs
      (fun i => by simpa [Fintype.card_fin] using hpeq i) hporth
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hhmP
    set θP : ℝ := φ + 3 / ∑ i : Fin 3, (c i - φ)⁻¹
    have hθP_pos : 0 < θP := by
      have hpos : 0 < 3 / ∑ i : Fin 3, (c i - φ)⁻¹ :=
        div_pos (by norm_num)
          (Finset.sum_pos (fun i _ => inv_pos.mpr (sub_pos.mpr (hφc i))) Finset.univ_nonempty)
      simp only [θP, φ]; linarith only [hpos]
    set s₁ : ℝ := c₁ + c₂ + c₃
    set s₂ : ℝ := c₁ * c₂ + c₂ * c₃ + c₃ * c₁
    set u : ℝ := s₁ - 3
    set v : ℝ := s₂ - 3
    have hD_pos : 0 < v - 2 * φ * u + 3 * (1 - φ) ^ 2 := by
      have h1 : (c₁ - φ) * (c₂ - φ) + (c₂ - φ) * (c₃ - φ) + (c₃ - φ) * (c₁ - φ) =
          v - 2 * φ * u + 3 * (1 - φ) ^ 2 := by
        simp only [v, u, s₁, s₂]; ring
      rw [← h1]
      have h1' : 0 < c₁ - φ := by simp only [φ]; linarith only [hc₁_ge]
      have h2' : 0 < c₂ - φ := by simp only [φ]; linarith only [hc₂_ge]
      have h3' : 0 < c₃ - φ := by simp only [φ]; linarith only [hc₃_ge]
      positivity
    have h1mθP :
        1 - θP = ((1 + 2 * φ) * v - φ * (2 + φ) * u) / (v - 2 * φ * u + 3 * (1 - φ) ^ 2) := by
      have hsum_inv :
          ∑ i : Fin 3, (c i - φ)⁻¹ =
            (v - 2 * φ * u + 3 * (1 - φ) ^ 2) / ((c₁ - φ) * (c₂ - φ) * (c₃ - φ)) := by
        have h1' : c₁ - φ ≠ 0 := by simp only [φ]; linarith only [hc₁_ge]
        have h2' : c₂ - φ ≠ 0 := by simp only [φ]; linarith only [hc₂_ge]
        have h3' : c₃ - φ ≠ 0 := by simp only [φ]; linarith only [hc₃_ge]
        rw [Fin.sum_univ_three]
        change (c₁ - φ)⁻¹ + (c₂ - φ)⁻¹ + (c₃ - φ)⁻¹ = _
        field_simp [h1', h2', h3']
        simp only [v, u, s₁, s₂]; ring
      have hprod_sub :
          (c₁ - φ) * (c₂ - φ) * (c₃ - φ) = 1 - φ * s₂ + φ ^ 2 * s₁ - φ ^ 3 := by
        have : (c₁ - φ) * (c₂ - φ) * (c₃ - φ) =
            c₁ * c₂ * c₃ - φ * (c₁ * c₂ + c₂ * c₃ + c₃ * c₁) +
            φ ^ 2 * (c₁ + c₂ + c₃) - φ ^ 3 := by ring
        rw [this, hcprod]
      have hθP_eq : θP = φ + 3 * (1 - φ * s₂ + φ ^ 2 * s₁ - φ ^ 3) / (v - 2 * φ * u + 3 * (1 - φ) ^ 2) := by
        simp only [θP]
        rw [hsum_inv, div_div_eq_mul_div, hprod_sub]
      rw [hθP_eq, eq_div_iff (ne_of_gt hD_pos)]
      have hmul :
          (1 - (φ + 3 * (1 - φ * s₂ + φ ^ 2 * s₁ - φ ^ 3) / (v - 2 * φ * u + 3 * (1 - φ) ^ 2))) *
            (v - 2 * φ * u + 3 * (1 - φ) ^ 2) =
          (1 - φ) * (v - 2 * φ * u + 3 * (1 - φ) ^ 2) - 3 * (1 - φ * s₂ + φ ^ 2 * s₁ - φ ^ 3) := by
        have hc := div_mul_cancel₀ (3 * (1 - φ * s₂ + φ ^ 2 * s₁ - φ ^ 3)) (ne_of_gt hD_pos)
        linear_combination -hc
      rw [hmul]
      simp only [v, u]
      ring
    have h1mθP_le : (17 / 3 : ℝ) * (1 - θP) ≤ 4 * u := by
      rw [h1mθP, mul_div_assoc', div_le_iff₀ hD_pos]
      exact cuboid3d_regime2_thetaP_bound hc₁ hc₂ hc₃ hcprod hsum_le
    set θ : ℝ := min θP θM
    have hθ_pos : 0 < θ := lt_min hθP_pos hθM_pos
    have hθ_le1 : θ ≤ 1 := le_trans (min_le_right _ _) hθM_le1
    have hPM_lb : θ * (Pv + Mv) ≤ θP * Pv + θM * Mv := by
      have h1 : θ * Pv ≤ θP * Pv := mul_le_mul_of_nonneg_right (min_le_left _ _) hPv_nn
      have h2 : θ * Mv ≤ θM * Mv := mul_le_mul_of_nonneg_right (min_le_right _ _) hMv_nn
      linarith only [h1, h2]
    have h1mθ_le : (17 / 3 : ℝ) * (1 - θ) ≤ 12 * (cbar - 1) := by
      have hu_eq : u = 3 * (cbar - 1) := by simp only [u, s₁, cbar, c₁, c₂, c₃]; ring
      change (17 / 3 : ℝ) * (1 - min θP θM) ≤ 12 * (cbar - 1)
      rcases min_choice θP θM with h | h
      · rw [h]; linarith only [h1mθP_le, hu_eq]
      · rw [h]; linarith only [h1mθM, hcbar_ge1]
    have hV :
        (L₀ + (5 / 6 : ℝ) * P4 * (cbar - 1)) * nv ≤ θ * (Pv + Mv) + (gb + 21) * P4 * nv := by
      have h1 :
          θ * (Pv + Mv) + (gb + 21) * P4 * nv - L₀ * nv =
            θ * Δv + (gb * P4 - (1 - θ) * (L₀ - 21 * P4)) * nv := by
        rw [hPMv]; ring
      have h2 : 0 ≤ θ * Δv := mul_nonneg (le_of_lt hθ_pos) hΔv
      have h3 : (5 / 6 : ℝ) * P4 * (cbar - 1) ≤ gb * P4 - (1 - θ) * (L₀ - 21 * P4) := by
        by_cases hL21 : 21 * P4 ≤ L₀
        · have hsub_le : (1 - θ) * (L₀ - 21 * P4) ≤ (1 - θ) * ((17 / 3 : ℝ) * P4) :=
            mul_le_mul_of_nonneg_left (by linarith only [hL₀_le]) (by linarith only [hθ_le1])
          have h12 : (1 - θ) * ((17 / 3 : ℝ) * P4) ≤ 12 * (cbar - 1) * P4 := by
            have heq : (1 - θ) * ((17 / 3 : ℝ) * P4) = ((17 / 3 : ℝ) * (1 - θ)) * P4 := by ring
            rw [heq]; exact mul_le_mul_of_nonneg_right h1mθ_le (le_of_lt hP4)
          nlinarith only [hsub_le, h12, hgb_ge15, hP4, hcbar_ge1]
        · have : (1 - θ) * (L₀ - 21 * P4) ≤ 0 := by nlinarith only [hθ_le1, hL21]
          nlinarith only [hgb_ge15, hP4, this, hcbar_ge1]
      nlinarith only [h1, h2, h3, hnv]
    have hW :
        (L₀ + (5 / 6 : ℝ) * P4 * (cbar - 1)) * nw ≤ φ * Pw + (gb + 21) * P4 * nw := by
      have h1 : 6 * P4 * nw ≤ φ * Pw := by simp only [φ, Pw, P4]; linarith only [hgapw]
      have hcbar_le : cbar - 1 ≤ 2 / 5 := by simp only [cbar]; linarith only [hsum_le]
      have h2 : L₀ + (5 / 6 : ℝ) * P4 * (cbar - 1) ≤ 6 * P4 + (gb + 21) * P4 := by
        nlinarith only [hL₀_le, hgb_ge15, hcbar_le, hcbar_ge1, hP4]
      have h2' : (L₀ + (5 / 6 : ℝ) * P4 * (cbar - 1)) * nw ≤ (6 * P4 + (gb + 21) * P4) * nw :=
        mul_le_mul_of_nonneg_right h2 hnw
      have h3 : (6 * P4 + (gb + 21) * P4) * nw = 6 * P4 * nw + (gb + 21) * P4 * nw := by ring
      exact h2'.trans (by rw [h3]; exact add_le_add h1 le_rfl)
    have hhmP' : θP * Pv + φ * Pw ≤ ∑ i : Fin 3, c i * (pv i + 2 * pvw i + pw i) := hhmP
    have hhmM' : θM * Mv ≤ ∑ i : Fin 3, m i * (mv i + 2 * mvw i + mw i) := hhmM
    have hgb_split : (gb + 21) * P4 * (nv + nw) = (gb + 21) * P4 * nv + (gb + 21) * P4 * nw := by ring
    rw [hgb_eq, hgb_split, mul_add]
    calc (L₀ + (5 / 6 : ℝ) * P4 * (cbar - 1)) * nv + (L₀ + (5 / 6 : ℝ) * P4 * (cbar - 1)) * nw
        ≤ (θ * (Pv + Mv) + (gb + 21) * P4 * nv) + (φ * Pw + (gb + 21) * P4 * nw) :=
            add_le_add hV hW
      _ = θ * (Pv + Mv) + φ * Pw + ((gb + 21) * P4 * nv + (gb + 21) * P4 * nw) := by ring
      _ ≤ (θP * Pv + θM * Mv) + φ * Pw + ((gb + 21) * P4 * nv + (gb + 21) * P4 * nw) :=
            add_le_add (add_le_add hPM_lb le_rfl) le_rfl
      _ = (θP * Pv + φ * Pw) + θM * Mv + ((gb + 21) * P4 * nv + (gb + 21) * P4 * nw) := by ring
      _ ≤ (∑ i : Fin 3, c i * (pv i + 2 * pvw i + pw i)) +
          (∑ i : Fin 3, m i * (mv i + 2 * mvw i + mw i)) +
          ((gb + 21) * P4 * nv + (gb + 21) * P4 * nw) :=
            add_le_add (add_le_add hhmP' hhmM') le_rfl

end ClampedPlate
