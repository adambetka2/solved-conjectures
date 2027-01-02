module

public import MembranePressure.LinearAlgebra
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped Matrix.Norms.Frobenius
open MeasureTheory Set Filter Topology

namespace MembranePressure

def isotropicDensity (F : Mat33) : EReal :=
  if 0 < F.det then
    ((‖F‖ ^ 4 / 12 + 1 / F.det - 7 / 4 : ℝ) : EReal)
  else
    ⊤

lemma frob_sq_ge_three_det_rpow (F : Mat33) (hdet : 0 < F.det) :
    3 * F.det ^ ((2 : ℝ) / 3) ≤ ‖F‖ ^ 2 := by
  set a := colNorm (matCol F 0)
  set b := colNorm (matCol F 1)
  set c := colNorm (matCol F 2)
  have ha : 0 ≤ a := colNorm_nonneg _
  have hb : 0 ≤ b := colNorm_nonneg _
  have hc : 0 ≤ c := colNorm_nonneg _
  have hhad : F.det ≤ a * b * c := (le_abs_self _).trans (abs_det_le_mul_colNorms F)
  have hsq : F.det ^ 2 ≤ a ^ 2 * b ^ 2 * c ^ 2 := by
    have h1 := pow_le_pow_left₀ (le_of_lt hdet) hhad 2
    linarith [show (a * b * c) ^ 2 = a ^ 2 * b ^ 2 * c ^ 2 by ring]
  have ham : (a ^ 2 * b ^ 2 * c ^ 2) ≤ ((a ^ 2 + b ^ 2 + c ^ 2) / 3) ^ 3 := by
    have h3 := am_gm_three_cube (a ^ (2 / 3 : ℝ)) (b ^ (2 / 3 : ℝ)) (c ^ (2 / 3 : ℝ))
      (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _) (Real.rpow_nonneg hc _)
    have ha3 : (a ^ (2 / 3 : ℝ)) ^ 3 = a ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
    have hb3 : (b ^ (2 / 3 : ℝ)) ^ 3 = b ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
    have hc3 : (c ^ (2 / 3 : ℝ)) ^ 3 = c ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num
    rw [ha3, hb3, hc3] at h3
    have hpow := pow_le_pow_left₀ (by positivity) h3 3
    have hprod : (a ^ (2 / 3 : ℝ) * b ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ)) ^ 3 =
        a ^ 2 * b ^ 2 * c ^ 2 := by
      rw [mul_pow, mul_pow, ha3, hb3, hc3]
    rwa [hprod] at hpow
  have hf := frobenius_norm_sq_mat33 F
  have hle_cube : (3 * F.det ^ ((2 : ℝ) / 3)) ^ 3 ≤ (‖F‖ ^ 2) ^ 3 := by
    have h1 : (F.det ^ ((2 : ℝ) / 3)) ^ 3 = F.det ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdet)]
      norm_num
    rw [mul_pow, h1, hf]
    have h2 : 27 * ((a ^ 2 + b ^ 2 + c ^ 2) / 3) ^ 3 = (a ^ 2 + b ^ 2 + c ^ 2) ^ 3 := by ring
    linarith [show (3 : ℝ) ^ 3 = 27 by norm_num]
  by_contra hlt
  have hgt : ‖F‖ ^ 2 < 3 * F.det ^ ((2 : ℝ) / 3) := lt_of_not_ge hlt
  have := pow_lt_pow_left₀ hgt (sq_nonneg _) (by norm_num : 3 ≠ 0)
  linarith

lemma frob_four_ge_nine_det_rpow (F : Mat33) (hdet : 0 < F.det) :
    9 * F.det ^ ((4 : ℝ) / 3) ≤ ‖F‖ ^ 4 := by
  have h := frob_sq_ge_three_det_rpow F hdet
  have hsq := pow_le_pow_left₀ (by positivity) h 2
  have h1 : (3 * F.det ^ ((2 : ℝ) / 3)) ^ 2 = 9 * F.det ^ ((4 : ℝ) / 3) := by
    have hp : (F.det ^ ((2 : ℝ) / 3)) ^ 2 = F.det ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdet)]
      norm_num
    rw [mul_pow, hp]
    norm_num
  have h2 : (‖F‖ ^ 2) ^ 2 = ‖F‖ ^ 4 := by ring
  linarith

lemma poly_seven_factor (t : ℝ) :
    3 * t ^ 7 - 7 * t ^ 3 + 4 =
      (t - 1) ^ 2 * (3 * t ^ 5 + 6 * t ^ 4 + 9 * t ^ 3 + 12 * t ^ 2 + 8 * t + 4) := by
  ring

lemma continuous_isotropicDensity : Continuous isotropicDensity := by
  rw [continuous_iff_continuousAt]
  intro F₀
  by_cases hpos : 0 < F₀.det
  · have hopen : IsOpen {F : Mat33 | 0 < F.det} := isOpen_lt continuous_const continuous_det_mat33
    have hmem : {F : Mat33 | 0 < F.det} ∈ 𝓝 F₀ := hopen.mem_nhds hpos
    have hcont_f : ContinuousAt
        (fun F : Mat33 => ((‖F‖ ^ 4 / 12 + 1 / F.det - 7 / 4 : ℝ) : EReal)) F₀ := by
      have hcoe : Continuous (fun r : ℝ => (r : EReal)) := EReal.continuous_coe_iff.mpr continuous_id
      refine hcoe.continuousAt.comp ?_
      have h1 : ContinuousAt (fun F : Mat33 => ‖F‖ ^ 4 / 12) F₀ :=
        ((continuous_norm.pow 4).div_const 12).continuousAt
      have h2 : ContinuousAt (fun F : Mat33 => 1 / F.det) F₀ :=
        continuousAt_const.div continuous_det_mat33.continuousAt (ne_of_gt hpos)
      exact (h1.add h2).sub continuousAt_const
    refine hcont_f.congr ?_
    filter_upwards [hmem] with F hF
    simp [isotropicDensity, hF]
  · have hle : F₀.det ≤ 0 := not_lt.mp hpos
    have hval : isotropicDensity F₀ = ⊤ := by simp [isotropicDensity, hpos]
    rw [ContinuousAt, hval, EReal.tendsto_nhds_top_iff_real]
    intro M
    let ε : ℝ := 1 / (max M 0 + 3)
    have hε : 0 < ε := by positivity
    have hopen : IsOpen {F : Mat33 | F.det < ε} := isOpen_lt continuous_det_mat33 continuous_const
    have hmem : {F : Mat33 | F.det < ε} ∈ 𝓝 F₀ := hopen.mem_nhds (lt_of_le_of_lt hle hε)
    filter_upwards [hmem] with F hF
    unfold isotropicDensity
    split_ifs with hFd
    · rw [EReal.coe_lt_coe_iff]
      have hinv : max M 0 + 3 < 1 / F.det := by
        rw [lt_div_iff₀ hFd]
        have := (lt_div_iff₀ (show (0 : ℝ) < max M 0 + 3 by positivity)).mp hF
        linarith
      have hnn : 0 ≤ ‖F‖ ^ 4 / 12 := by positivity
      linarith [le_max_left M 0]
    · exact EReal.coe_lt_top M

theorem isotropic_membraneHypotheses :
    MembraneHypotheses isotropicDensity 4 (1 / 12) (7 / 4) := by
  refine ⟨by norm_num, by norm_num, by norm_num, continuous_isotropicDensity, ?_, ?_, ?_⟩
  · intro F
    unfold isotropicDensity
    split_ifs with hdet
    · exact ⟨fun h => absurd h (EReal.coe_ne_top _), fun h => absurd hdet (not_lt.mpr h)⟩
    · exact ⟨fun _ => not_lt.mp hdet, fun _ => rfl⟩
  · intro F
    unfold isotropicDensity
    split_ifs with hdet
    · rw [EReal.coe_le_coe_iff]
      have hpow : ‖F‖ ^ (4 : ℝ) = ‖F‖ ^ (4 : ℕ) := Real.rpow_natCast ‖F‖ 4
      rw [hpow]
      have hinv : 0 < 1 / F.det := div_pos one_pos hdet
      linarith
    · exact le_top
  · intro δ hδ
    refine ⟨max (1 / 12) (1 / δ), by positivity, fun F hF => ?_⟩
    have hdet : 0 < F.det := lt_of_lt_of_le hδ hF
    unfold isotropicDensity
    simp only [hdet, ↓reduceIte, EReal.coe_le_coe_iff]
    have hpow : ‖F‖ ^ (4 : ℝ) = ‖F‖ ^ (4 : ℕ) := Real.rpow_natCast ‖F‖ 4
    rw [hpow]
    have hinv : 1 / F.det ≤ 1 / δ := one_div_le_one_div_of_le hδ hF
    have hC1 : (1 / 12 : ℝ) ≤ max (1 / 12) (1 / δ) := le_max_left _ _
    have hC2 : 1 / δ ≤ max (1 / 12) (1 / δ) := le_max_right _ _
    have hn4 : 0 ≤ ‖F‖ ^ 4 := by positivity
    nlinarith

theorem isotropic_isotropic : Isotropic isotropicDensity := by
  intro R hR Q hQ F
  have hdet : (R * F * Q).det = F.det := by
    rw [Matrix.det_mul, Matrix.det_mul,
      (Matrix.mem_specialOrthogonalGroup_iff.mp hR).2,
      (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).2, one_mul, mul_one]
  have hnorm : ‖R * F * Q‖ = ‖F‖ := by
    rw [frobenius_norm_mul_so3_right hQ, frobenius_norm_mul_so3_left hR]
  simp [isotropicDensity, hdet, hnorm]

theorem isotropic_frameIndifferent : FrameIndifferent isotropicDensity := by
  intro R hR F
  have h1 : (1 : Mat33) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.one_mem _
  simpa [mul_one] using isotropic_isotropic R hR 1 h1 F

theorem isotropic_smoothOn_posDet :
    ContDiffOn ℝ ⊤ (fun F : Mat33 => ‖F‖ ^ 4 / 12 + 1 / F.det - 7 / 4) {F : Mat33 | 0 < F.det} := by
  have hnorm4 : ContDiff ℝ ⊤ (fun F : Mat33 => ‖F‖ ^ 4) := by
    have heq : (fun F : Mat33 => ‖F‖ ^ 4) =
        fun F => (∑ i : Fin 3, ∑ j : Fin 3, (F i j) ^ 2) ^ 2 := by
      ext F
      have hsq := frobenius_norm_sq_mat33 F
      have hsum : ∑ i : Fin 3, ∑ j : Fin 3, (F i j) ^ 2 =
          colNorm (matCol F 0) ^ 2 + colNorm (matCol F 1) ^ 2 + colNorm (matCol F 2) ^ 2 := by
        simp only [Fin.sum_univ_three, colNorm_sq, matCol]
        ring
      rw [hsum, ← hsq]
      ring
    rw [heq]
    have hentry : ∀ i j : Fin 3, ContDiff ℝ ⊤ (fun F : Mat33 => F i j) := by
      intro i j
      exact (LinearMap.toContinuousLinearMap
        { toFun := fun F : Mat33 => F i j
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }).contDiff
    refine (ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hentry i j).pow 2).pow 2
  have hdet_cd : ContDiff ℝ ⊤ (fun F : Mat33 => F.det) := by
    have heq : (fun F : Mat33 => F.det) =
        fun F => dot3 (matCol F 2) (cross3 (matCol F 0) (matCol F 1)) :=
      funext det_eq_dot3_cross3
    rw [heq]
    have hentry : ∀ i j : Fin 3, ContDiff ℝ ⊤ (fun F : Mat33 => F i j) := by
      intro i j
      exact (LinearMap.toContinuousLinearMap
        { toFun := fun F : Mat33 => F i j
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }).contDiff
    unfold dot3 cross3 matCol
    refine (((hentry 0 2).mul (((hentry 1 0).mul (hentry 2 1)).sub ((hentry 2 0).mul (hentry 1 1)))).add
      ((hentry 1 2).mul (((hentry 2 0).mul (hentry 0 1)).sub ((hentry 0 0).mul (hentry 2 1))))).add
      ((hentry 2 2).mul (((hentry 0 0).mul (hentry 1 1)).sub ((hentry 1 0).mul (hentry 0 1))))
  have h1 : ContDiffOn ℝ ⊤ (fun F : Mat33 => ‖F‖ ^ 4 / 12) {F : Mat33 | 0 < F.det} :=
    (hnorm4.div_const 12).contDiffOn
  have h2 : ContDiffOn ℝ ⊤ (fun F : Mat33 => 1 / F.det) {F : Mat33 | 0 < F.det} :=
    (contDiffOn_const (c := (1 : ℝ))).div hdet_cd.contDiffOn (fun F hF => ne_of_gt hF)
  exact (h1.add h2).sub contDiffOn_const

theorem isotropic_stressFree : StressFree isotropicDensity := by
  constructor
  · intro F
    unfold isotropicDensity
    split_ifs with hdet
    · rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff]
      have hf4 := frob_four_ge_nine_det_rpow F hdet
      set t : ℝ := F.det ^ ((1 : ℝ) / 3)
      have ht_pos : 0 < t := Real.rpow_pos_of_pos hdet _
      have ht3 : t ^ 3 = F.det := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdet)]; norm_num
      have ht4 : t ^ 4 = F.det ^ ((4 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdet)]; norm_num
      have hfac := poly_seven_factor t
      have hpoly : 0 ≤ 3 * t ^ 7 - 7 * t ^ 3 + 4 := by
        rw [hfac]
        positivity
      have hdiv : 0 ≤ (3 * t ^ 7 - 7 * t ^ 3 + 4) / (4 * t ^ 3) := by positivity
      have heq : 3 / 4 * t ^ 4 + 1 / t ^ 3 - 7 / 4 = (3 * t ^ 7 - 7 * t ^ 3 + 4) / (4 * t ^ 3) := by
        field_simp
        ring
      rw [← ht4] at hf4
      rw [← ht3]
      linarith
    · exact le_top
  · intro F
    constructor
    · intro hzero
      unfold isotropicDensity at hzero
      split_ifs at hzero with hdet
      · rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_eq_coe_iff] at hzero
        have hf4 := frob_four_ge_nine_det_rpow F hdet
        set t : ℝ := F.det ^ ((1 : ℝ) / 3)
        have ht_pos : 0 < t := Real.rpow_pos_of_pos hdet _
        have ht3 : t ^ 3 = F.det := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdet)]; norm_num
        have ht4 : t ^ 4 = F.det ^ ((4 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdet)]; norm_num
        have hfac := poly_seven_factor t
        have heq : 3 / 4 * t ^ 4 + 1 / t ^ 3 - 7 / 4 =
            (3 * t ^ 7 - 7 * t ^ 3 + 4) / (4 * t ^ 3) := by
          field_simp; ring
        have hpoly_le : (3 * t ^ 7 - 7 * t ^ 3 + 4) / (4 * t ^ 3) ≤ 0 := by
          rw [← heq]
          rw [← ht4] at hf4
          rw [← ht3] at hzero
          linarith
        have hpoly0 : 3 * t ^ 7 - 7 * t ^ 3 + 4 ≤ 0 := by
          have := mul_nonpos_of_nonpos_of_nonneg hpoly_le (show (0 : ℝ) ≤ 4 * t ^ 3 by positivity)
          rwa [div_mul_cancel₀ _ (by positivity)] at this
        have ht_eq : t = 1 := by
          rw [hfac] at hpoly0
          have hpos2 : 0 < 3 * t ^ 5 + 6 * t ^ 4 + 9 * t ^ 3 + 12 * t ^ 2 + 8 * t + 4 := by
            positivity
          have hsq_le : (t - 1) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hpoly0 hpos2
          have hsq0 : (t - 1) ^ 2 = 0 := le_antisymm hsq_le (sq_nonneg _)
          linarith [sq_eq_zero_iff.mp hsq0]
        have hdet1 : F.det = 1 := by rw [← ht3, ht_eq]; norm_num
        have hf4_eq : ‖F‖ ^ 4 = 9 := by rw [hdet1] at hzero; linarith
        have hfsq_eq : ‖F‖ ^ 2 = 3 := by
          have hnn : 0 ≤ ‖F‖ ^ 2 := sq_nonneg _
          nlinarith [show (‖F‖ ^ 2) ^ 2 = ‖F‖ ^ 4 by ring]
        set a := colNorm (matCol F 0)
        set b := colNorm (matCol F 1)
        set c := colNorm (matCol F 2)
        have ha : 0 ≤ a := colNorm_nonneg _
        have hb : 0 ≤ b := colNorm_nonneg _
        have hc : 0 ≤ c := colNorm_nonneg _
        have hsum_sq : a ^ 2 + b ^ 2 + c ^ 2 = 3 := by
          rw [← frobenius_norm_sq_mat33 F, hfsq_eq]
        have hhad : 1 ≤ a * b * c := by
          rw [← hdet1]
          exact (le_abs_self _).trans (abs_det_le_mul_colNorms F)
        have hsum_cube : (a ^ 2 + b ^ 2 + c ^ 2) / 3 = 1 := by linarith
        have hprod_le : a * b * c ≤ 1 := by
          have h1 : a ^ 2 * b ^ 2 * c ^ 2 ≤ 1 := by
            have ham := am_gm_three_cube (a ^ (2 / 3 : ℝ)) (b ^ (2 / 3 : ℝ)) (c ^ (2 / 3 : ℝ))
              (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _) (Real.rpow_nonneg hc _)
            have ha3 : (a ^ (2 / 3 : ℝ)) ^ 3 = a ^ 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
            have hb3 : (b ^ (2 / 3 : ℝ)) ^ 3 = b ^ 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
            have hc3 : (c ^ (2 / 3 : ℝ)) ^ 3 = c ^ 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num
            rw [ha3, hb3, hc3, hsum_cube] at ham
            have hpow := pow_le_pow_left₀ (by positivity) ham 3
            have hprod : (a ^ (2 / 3 : ℝ) * b ^ (2 / 3 : ℝ) * c ^ (2 / 3 : ℝ)) ^ 3 =
                a ^ 2 * b ^ 2 * c ^ 2 := by
              rw [mul_pow, mul_pow, ha3, hb3, hc3]
            rw [hprod, one_pow] at hpow
            exact hpow
          nlinarith [show (a * b * c) ^ 2 = a ^ 2 * b ^ 2 * c ^ 2 by ring,
            mul_nonneg (mul_nonneg ha hb) hc]
        have hprod1 : a * b * c = 1 := le_antisymm hprod_le hhad
        have hsum_ge3 : 3 ≤ a + b + c := by
          have ham := am_gm_three_cube (a ^ (1 / 3 : ℝ)) (b ^ (1 / 3 : ℝ)) (c ^ (1 / 3 : ℝ))
            (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _) (Real.rpow_nonneg hc _)
          have ha3 : (a ^ (1 / 3 : ℝ)) ^ 3 = a := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
          have hb3 : (b ^ (1 / 3 : ℝ)) ^ 3 = b := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
          have hc3 : (c ^ (1 / 3 : ℝ)) ^ 3 = c := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hc]; norm_num
          rw [ha3, hb3, hc3] at ham
          set p3 := a ^ (1 / 3 : ℝ) * b ^ (1 / 3 : ℝ) * c ^ (1 / 3 : ℝ)
          have hp3_nn : 0 ≤ p3 := by positivity
          have hp3_cube : p3 ^ 3 = 1 := by
            dsimp only [p3]
            rw [mul_pow, mul_pow, ha3, hb3, hc3, hprod1]
          have hp3_one : p3 = 1 := by
            have hfac3 : (p3 - 1) * (p3 ^ 2 + p3 + 1) = 0 := by linarith
            rcases mul_eq_zero.mp hfac3 with h | h
            · linarith
            · nlinarith
          linarith
        have hsq_exp : (a - 1) ^ 2 + (b - 1) ^ 2 + (c - 1) ^ 2 =
            (a ^ 2 + b ^ 2 + c ^ 2) - 2 * (a + b + c) + 3 := by ring
        have hsq_le0 : (a - 1) ^ 2 + (b - 1) ^ 2 + (c - 1) ^ 2 ≤ 0 := by linarith
        have ha_sq : (a - 1) ^ 2 = 0 := by
          linarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (c - 1)]
        have hb_sq : (b - 1) ^ 2 = 0 := by
          linarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (c - 1)]
        have hc_sq : (c - 1) ^ 2 = 0 := by
          linarith [sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (c - 1)]
        have ha1 : a = 1 := by linarith [sq_eq_zero_iff.mp ha_sq]
        have hb1 : b = 1 := by linarith [sq_eq_zero_iff.mp hb_sq]
        have hc1 : c = 1 := by linarith [sq_eq_zero_iff.mp hc_sq]
        exact mem_so3_of_unit_cols_det_one hdet1 ha1 hb1 hc1
      · exact absurd hzero EReal.top_ne_zero
    · intro hF
      have hdet : F.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hF).2
      have hnorm : ‖F‖ = ‖(1 : Mat33)‖ := by
        simpa [mul_one] using frobenius_norm_mul_so3_left hF (1 : Mat33)
      have h1sq : ‖(1 : Mat33)‖ ^ 2 = 3 := by
        rw [frobenius_norm_sq_mat33]
        simp [colNorm_sq, matCol]
        norm_num
      have hf4 : ‖F‖ ^ 4 = 9 := by
        rw [hnorm]
        nlinarith [show ‖(1 : Mat33)‖ ^ 4 = (‖(1 : Mat33)‖ ^ 2) ^ 2 by ring]
      unfold isotropicDensity
      rw [hdet, hf4]
      simp only [zero_lt_one, ↓reduceIte]
      norm_num

theorem isotropic_linearDetControl : LinearDetControl isotropicDensity (1 / 8) := by
  refine ⟨by norm_num, fun F hF => ?_⟩
  unfold isotropicDensity
  split_ifs with hdet
  · rw [EReal.coe_le_coe_iff]
    have hgt2 : 2 < F.det := by
      rcases lt_or_ge (F.det - 1) 0 with hneg | hnn
      · rw [abs_of_neg hneg] at hF
        linarith
      · rw [abs_of_nonneg hnn] at hF
        linarith
    have habs : |F.det - 1| = F.det - 1 := abs_of_pos (by linarith)
    rw [habs]
    have hf4 := frob_four_ge_nine_det_rpow F hdet
    set t : ℝ := F.det ^ ((1 : ℝ) / 3)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hdet _
    have ht3 : t ^ 3 = F.det := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdet)]; norm_num
    have ht4 : t ^ 4 = F.det ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdet)]; norm_num
    have ht_ge : (5 / 4 : ℝ) < t := by
      by_contra hle
      have h1 : t ≤ 5 / 4 := not_lt.mp hle
      have h2 := pow_le_pow_left₀ (le_of_lt ht_pos) h1 3
      norm_num at h2
      linarith
    have hinv : 0 < 1 / F.det := div_pos one_pos hdet
    have hkey : 6 * t ^ 4 - t ^ 3 > 13 := by
      have h1 : 6 * t - 1 > 13 / 2 := by linarith
      have h2 : t ^ 3 * (6 * t - 1) > 2 * (13 / 2) := by nlinarith
      linarith [show t ^ 3 * (6 * t - 1) = 6 * t ^ 4 - t ^ 3 by ring]
    rw [← ht4] at hf4
    linarith
  · exact le_top

lemma isotropic_not_const_shift_pos (π : ℝ) (hπ : 0 < π)
    (E : (Mat32 → EReal) → (Mat32 → EReal))
    (hE_lo : ∀ (f : Mat32 → EReal) (h : Mat32 → ℝ), Continuous h → ConvexOn ℝ Set.univ h →
      (∀ ζ, (h ζ : EReal) ≤ f ζ) → ∀ ξ, (h ξ : EReal) ≤ E f ξ)
    (hE_hi : ∀ (f : Mat32 → EReal) (ξ : Mat32), f ξ ≠ ⊥ → E f ξ ≤ f ξ) :
    ¬ ∃ c : ℝ, ∀ ξ : Mat32,
      E (reducedDensity (pressureDensity isotropicDensity π)) ξ =
        E (reducedDensity isotropicDensity) ξ + (c : EReal) := by
  rintro ⟨c, hc⟩
  have hW_nn : ∀ ζ : Mat32, (0 : EReal) ≤ reducedDensity isotropicDensity ζ := fun ζ =>
    le_iInf fun a => isotropic_stressFree.1 _
  have hW_nbot : ∀ ζ : Mat32, reducedDensity isotropicDensity ζ ≠ ⊥ := fun ζ =>
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hW_nn ζ))
  have hWπ_lo : ∀ ζ : Mat32,
      ((1 / 12 * ‖ζ‖ ^ 4 + (2 * Real.sqrt π - 7 / 4) : ℝ) : EReal) ≤
        reducedDensity (pressureDensity isotropicDensity π) ζ := by
    intro ζ
    refine le_iInf fun a => ?_
    unfold pressureDensity isotropicDensity
    split_ifs with hdet
    · rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have hfsq := frobenius_norm_withThirdCol_sq ζ a
      have hf4 : ‖ζ‖ ^ 4 ≤ ‖withThirdCol ζ a‖ ^ 4 := by
        have h1 : ‖ζ‖ ^ 2 ≤ ‖withThirdCol ζ a‖ ^ 2 := by
          rw [hfsq]; linarith [sq_nonneg (colNorm a)]
        have h2 := pow_le_pow_left₀ (sq_nonneg ‖ζ‖) h1 2
        linarith [show (‖ζ‖ ^ 2) ^ 2 = ‖ζ‖ ^ 4 by ring,
          show (‖withThirdCol ζ a‖ ^ 2) ^ 2 = ‖withThirdCol ζ a‖ ^ 4 by ring]
      have hinv := am_gm_two_inv π (withThirdCol ζ a).det (le_of_lt hπ) hdet
      linarith
    · rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  have hWπ_nbot : ∀ ζ : Mat32, reducedDensity (pressureDensity isotropicDensity π) ζ ≠ ⊥ := fun ζ =>
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (hWπ_lo ζ))
  have hc_lt : c < 2 * Real.sqrt π := by
    by_cases hsmall : π < 4
    · have hlo0 : (0 : EReal) ≤ E (reducedDensity isotropicDensity) (flatMat 1) :=
        hE_lo _ (fun _ => 0) continuous_const (convexOn_const 0 convex_univ) hW_nn (flatMat 1)
      let a1 : Fin 3 → ℝ := fun i => if i = 2 then 1 else 0
      have hhi0 : E (reducedDensity (pressureDensity isotropicDensity π)) (flatMat 1) ≤
          (π : EReal) := by
        calc
          E (reducedDensity (pressureDensity isotropicDensity π)) (flatMat 1)
              ≤ reducedDensity (pressureDensity isotropicDensity π) (flatMat 1) :=
            hE_hi _ _ (hWπ_nbot _)
          _ ≤ pressureDensity isotropicDensity π (withThirdCol (flatMat 1) a1) := iInf_le _ a1
          _ = (π : EReal) := by
            have hdet : (withThirdCol (flatMat 1) a1).det = 1 := by
              simpa [a1] using det_withThirdCol_flatMat 1 1
            have hfsq : ‖withThirdCol (flatMat 1) a1‖ ^ 2 = 3 := by
              rw [frobenius_norm_withThirdCol_sq, frobenius_norm_sq_flatMat,
                colNorm_e3_smul, abs_one]
              norm_num
            have hf4 : ‖withThirdCol (flatMat 1) a1‖ ^ 4 = 9 := by
              nlinarith [show ‖withThirdCol (flatMat 1) a1‖ ^ 4 =
                (‖withThirdCol (flatMat 1) a1‖ ^ 2) ^ 2 by ring]
            unfold pressureDensity isotropicDensity
            rw [hdet, hf4]
            simp only [zero_lt_one, ↓reduceIte, ← EReal.coe_add]
            congr 1; ring
      have hc_le : c ≤ π := by
        have h1 : (0 : EReal) + (c : EReal) ≤ (π : EReal) := by
          calc
            (0 : EReal) + (c : EReal) ≤ E (reducedDensity isotropicDensity) (flatMat 1) + (c : EReal) :=
              add_le_add hlo0 le_rfl
            _ = E (reducedDensity (pressureDensity isotropicDensity π)) (flatMat 1) := (hc _).symm
            _ ≤ (π : EReal) := hhi0
        rw [zero_add, EReal.coe_le_coe_iff] at h1
        exact h1
      have hπ_lt : π < 2 * Real.sqrt π := by
        have hsq : Real.sqrt π ^ 2 = π := Real.sq_sqrt (le_of_lt hπ)
        have hsp : 0 < Real.sqrt π := Real.sqrt_pos.mpr hπ
        nlinarith
      linarith
    · have hge4 : 4 ≤ π := not_lt.mp hsmall
      let γ : ℝ := π ^ (-(1 : ℝ) / 6)
      have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hπ _
      have hγ3 : γ ^ 3 = 1 / Real.sqrt π := by
        have h1 : γ ^ 3 = π ^ (-(1 : ℝ) / 2) := by
          rw [show γ ^ 3 = γ ^ (3 : ℝ) from (Real.rpow_natCast γ 3).symm,
            ← Real.rpow_mul (le_of_lt hπ)]
          norm_num
        rw [h1, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (le_of_lt hπ)]
        norm_num
      have hγ_le1 : γ ≤ 1 := by
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      have hγ4_le1 : γ ^ 4 ≤ 1 := pow_le_one₀ (le_of_lt hγ_pos) hγ_le1
      have hlo0 : (0 : EReal) ≤ E (reducedDensity isotropicDensity) (flatMat γ) :=
        hE_lo _ (fun _ => 0) continuous_const (convexOn_const 0 convex_univ) hW_nn (flatMat γ)
      let aγ : Fin 3 → ℝ := fun i => if i = 2 then γ else 0
      have hhi0 : E (reducedDensity (pressureDensity isotropicDensity π)) (flatMat γ) ≤
          ((2 * Real.sqrt π - 1 : ℝ) : EReal) := by
        calc
          E (reducedDensity (pressureDensity isotropicDensity π)) (flatMat γ)
              ≤ reducedDensity (pressureDensity isotropicDensity π) (flatMat γ) :=
            hE_hi _ _ (hWπ_nbot _)
          _ ≤ pressureDensity isotropicDensity π (withThirdCol (flatMat γ) aγ) := iInf_le _ aγ
          _ ≤ ((2 * Real.sqrt π - 1 : ℝ) : EReal) := by
            have hdet : (withThirdCol (flatMat γ) aγ).det = γ ^ 3 := by
              have h1 := det_withThirdCol_flatMat γ γ
              have h2 : γ ^ 2 * γ = γ ^ 3 := by ring
              simpa [aγ, h2] using h1
            have hfsq : ‖withThirdCol (flatMat γ) aγ‖ ^ 2 = 3 * γ ^ 2 := by
              rw [frobenius_norm_withThirdCol_sq, frobenius_norm_sq_flatMat,
                colNorm_e3_smul, abs_of_pos hγ_pos]
              ring
            have hf4 : ‖withThirdCol (flatMat γ) aγ‖ ^ 4 = 9 * γ ^ 4 := by
              nlinarith [show ‖withThirdCol (flatMat γ) aγ‖ ^ 4 =
                (‖withThirdCol (flatMat γ) aγ‖ ^ 2) ^ 2 by ring]
            have hsp : 0 < Real.sqrt π := Real.sqrt_pos.mpr hπ
            have hsq : Real.sqrt π ^ 2 = π := Real.sq_sqrt (le_of_lt hπ)
            have hpos_inv : 0 < 1 / Real.sqrt π := div_pos one_pos hsp
            unfold pressureDensity isotropicDensity
            rw [hdet, hf4, hγ3]
            simp only [hpos_inv, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff]
            have hinv : 1 / (1 / Real.sqrt π) + π * (1 / Real.sqrt π) = 2 * Real.sqrt π := by
              field_simp
              nlinarith
            linarith
      have hc_le : c ≤ 2 * Real.sqrt π - 1 := by
        have h1 : (0 : EReal) + (c : EReal) ≤ ((2 * Real.sqrt π - 1 : ℝ) : EReal) := by
          calc
            (0 : EReal) + (c : EReal) ≤ E (reducedDensity isotropicDensity) (flatMat γ) + (c : EReal) :=
              add_le_add hlo0 le_rfl
            _ = E (reducedDensity (pressureDensity isotropicDensity π)) (flatMat γ) := (hc _).symm
            _ ≤ ((2 * Real.sqrt π - 1 : ℝ) : EReal) := hhi0
        rw [zero_add, EReal.coe_le_coe_iff] at h1
        exact h1
      linarith
  let r : ℝ := max 1 (3 / (2 * Real.sqrt π - c))
  have hr_ge1 : 1 ≤ r := le_max_left _ _
  have hr_pos : 0 < r := lt_of_lt_of_le one_pos hr_ge1
  let ξr : Mat32 := flatMat (r ^ 2)
  let ar : Fin 3 → ℝ := fun i => if i = 2 then 1 / r ^ 3 else 0
  have hdet_r : (withThirdCol ξr ar).det = r := by
    have h1 := det_withThirdCol_flatMat (r ^ 2) (1 / r ^ 3)
    have h2 : (r ^ 2) ^ 2 * (1 / r ^ 3) = r := by field_simp
    calc
      (withThirdCol ξr ar).det = (r ^ 2) ^ 2 * (1 / r ^ 3) := h1
      _ = r := h2
  have hlo_r : ((r ^ 8 / 3 + 2 * Real.sqrt π - 7 / 4 : ℝ) : EReal) ≤
      E (reducedDensity (pressureDensity isotropicDensity π)) ξr := by
    have hq := hE_lo _ (fun ζ => 1 / 12 * ‖ζ‖ ^ 4 + (2 * Real.sqrt π - 7 / 4))
      (continuous_affine_frobFour (1 / 12) (2 * Real.sqrt π - 7 / 4))
      (convexOn_affine_frobFour (1 / 12) (2 * Real.sqrt π - 7 / 4) (by norm_num))
      hWπ_lo ξr
    have hf4 : ‖ξr‖ ^ 4 = 4 * r ^ 8 := by
      have hsq : ‖ξr‖ ^ 2 = 2 * r ^ 4 := by
        have := frobenius_norm_sq_flatMat (r ^ 2)
        dsimp only [ξr]; linarith [show 2 * (r ^ 2) ^ 2 = 2 * r ^ 4 by ring]
      nlinarith [show ‖ξr‖ ^ 4 = (‖ξr‖ ^ 2) ^ 2 by ring]
    have hval : 1 / 12 * ‖ξr‖ ^ 4 + (2 * Real.sqrt π - 7 / 4) =
        r ^ 8 / 3 + 2 * Real.sqrt π - 7 / 4 := by
      rw [hf4]; ring
    rwa [hval] at hq
  have hhi_r : E (reducedDensity isotropicDensity) ξr ≤
      ((r ^ 8 / 3 + 2 / r - 7 / 4 : ℝ) : EReal) := by
    calc
      E (reducedDensity isotropicDensity) ξr ≤ reducedDensity isotropicDensity ξr :=
        hE_hi _ _ (hW_nbot _)
      _ ≤ isotropicDensity (withThirdCol ξr ar) := iInf_le _ ar
      _ ≤ ((r ^ 8 / 3 + 2 / r - 7 / 4 : ℝ) : EReal) := by
        unfold isotropicDensity
        rw [hdet_r]
        simp only [hr_pos, ↓reduceIte, EReal.coe_le_coe_iff]
        have hfsq : ‖withThirdCol ξr ar‖ ^ 2 = 2 * r ^ 4 + 1 / r ^ 6 := by
          rw [frobenius_norm_withThirdCol_sq, frobenius_norm_sq_flatMat,
            colNorm_e3_smul, abs_of_pos (by positivity)]
          field_simp
        have hf4 : ‖withThirdCol ξr ar‖ ^ 4 / 12 =
            r ^ 8 / 3 + 1 / (3 * r ^ 2) + 1 / (12 * r ^ 12) := by
          have hsq4 : ‖withThirdCol ξr ar‖ ^ 4 = (2 * r ^ 4 + 1 / r ^ 6) ^ 2 := by
            rw [← hfsq]; ring
          rw [hsq4]
          field_simp
          ring
        have h1 : 1 / (3 * r ^ 2) ≤ 1 / (3 * r) := by
          have : 3 * r ≤ 3 * r ^ 2 := by nlinarith
          exact one_div_le_one_div_of_le (by positivity) this
        have h2 : 1 / (12 * r ^ 12) ≤ 1 / (12 * r) := by
          have hr12 : r ≤ r ^ 12 := by
            have h11 : 1 ≤ r ^ 11 := one_le_pow₀ hr_ge1
            nlinarith [show r ^ 12 = r * r ^ 11 by ring]
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        have hsum : 1 / (3 * r) + 1 / (12 * r) + 1 / r ≤ 2 / r := by
          have : 2 / r - (1 / (3 * r) + 1 / (12 * r) + 1 / r) = 7 / (12 * r) := by
            field_simp; ring
          have hpos7 : 0 ≤ 7 / (12 * r) := by positivity
          linarith
        linarith
  have hc_ge : 2 * Real.sqrt π - 2 / r ≤ c := by
    have h1 : ((r ^ 8 / 3 + 2 * Real.sqrt π - 7 / 4 : ℝ) : EReal) ≤
        ((r ^ 8 / 3 + 2 / r - 7 / 4 : ℝ) : EReal) + (c : EReal) := by
      calc
        ((r ^ 8 / 3 + 2 * Real.sqrt π - 7 / 4 : ℝ) : EReal)
            ≤ E (reducedDensity (pressureDensity isotropicDensity π)) ξr := hlo_r
        _ = E (reducedDensity isotropicDensity) ξr + (c : EReal) := hc ξr
        _ ≤ ((r ^ 8 / 3 + 2 / r - 7 / 4 : ℝ) : EReal) + (c : EReal) := add_le_add hhi_r le_rfl
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    linarith
  have hr_ge : 3 / (2 * Real.sqrt π - c) ≤ r := le_max_right _ _
  have h2r : 2 / r < 2 * Real.sqrt π - c := by
    have hpos : 0 < 2 * Real.sqrt π - c := sub_pos.mpr hc_lt
    have hmul : 3 ≤ r * (2 * Real.sqrt π - c) := by
      rwa [div_le_iff₀ hpos] at hr_ge
    rw [div_lt_iff₀ hr_pos]
    linarith
  linarith

lemma isotropic_neg_pressure_divergence {π : ℝ} (hπ : π < 0) (M : ℝ) :
    ∃ (ξ : Mat32) (hi lo : ℝ),
      quasiconvexCellEnvelope (reducedDensity (pressureDensity isotropicDensity π)) ξ ≤
        (hi : EReal) ∧
      (lo : EReal) ≤ quasiconvexEnvelope (reducedDensity isotropicDensity) ξ ∧
      hi - lo < M := by
  let p : ℝ := -π
  have hp : 0 < p := neg_pos.mpr hπ
  let t : ℝ := 3 / 2 * p
  have ht : 0 < t := by positivity
  let lam : ℝ := max 1 (Real.sqrt ((|M| + t ^ 4 / 12 + 1 / t + 1) / (3 / 4 * p ^ 2)) + 1)
  have hlam_ge1 : 1 ≤ lam := le_max_left _ _
  have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos hlam_ge1
  let ξ : Mat32 := flatMat lam
  let a : Fin 3 → ℝ := fun i => if i = 2 then t else 0
  have hdet : (withThirdCol ξ a).det = lam ^ 2 * t := by
    simpa [ξ, a] using det_withThirdCol_flatMat lam t
  have hdet_pos : 0 < (withThirdCol ξ a).det := by rw [hdet]; positivity
  let hi : ℝ := (2 * lam ^ 2 + t ^ 2) ^ 2 / 12 + 1 / (lam ^ 2 * t) - 7 / 4 + π * (lam ^ 2 * t)
  let lo : ℝ := lam ^ 4 / 3 - 7 / 4
  refine ⟨ξ, hi, lo, ?_, ?_, ?_⟩
  · have hnbot : reducedDensity (pressureDensity isotropicDensity π) ξ ≠ ⊥ := by
      have hlo_all : ∀ b : Fin 3 → ℝ,
          ((-(1 / 4 * p ^ 4) - 7 / 4 : ℝ) : EReal) ≤
            pressureDensity isotropicDensity π (withThirdCol ξ b) := by
        intro b
        unfold pressureDensity isotropicDensity
        split_ifs with hdb
        · rw [← EReal.coe_add, EReal.coe_le_coe_iff]
          have hf4 := frob_four_ge_nine_det_rpow (withThirdCol ξ b) hdb
          set s : ℝ := (withThirdCol ξ b).det ^ ((1 : ℝ) / 3)
          have hs_pos : 0 < s := Real.rpow_pos_of_pos hdb _
          have hs3 : s ^ 3 = (withThirdCol ξ b).det := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdb)]; norm_num
          have hs4 : s ^ 4 = (withThirdCol ξ b).det ^ ((4 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdb)]; norm_num
          have h1 : -(1 / 4 * p ^ 4) ≤ 3 / 4 * s ^ 4 - p * s ^ 3 := by
            have hpoly : 3 / 4 * s ^ 4 - p * s ^ 3 + 1 / 4 * p ^ 4 =
                1 / 4 * (s - p) ^ 2 * (3 * s ^ 2 + 2 * p * s + p ^ 2) := by ring
            have hnn : 0 ≤ 1 / 4 * (s - p) ^ 2 * (3 * s ^ 2 + 2 * p * s + p ^ 2) := by
              positivity
            linarith
          rw [← hs4] at hf4
          have hπp : π = -p := by dsimp only [p]; ring
          rw [hπp, ← hs3]
          have hinv : 0 < 1 / s ^ 3 := by positivity
          linarith
        · rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
          exact le_top
      have hinf : ((-(1 / 4 * p ^ 4) - 7 / 4 : ℝ) : EReal) ≤
          reducedDensity (pressureDensity isotropicDensity π) ξ := le_iInf hlo_all
      exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hinf)
    calc
      quasiconvexCellEnvelope (reducedDensity (pressureDensity isotropicDensity π)) ξ
          ≤ reducedDensity (pressureDensity isotropicDensity π) ξ :=
        quasiconvexCellEnvelope_le hnbot
      _ ≤ pressureDensity isotropicDensity π (withThirdCol ξ a) := iInf_le _ a
      _ = (hi : EReal) := by
        unfold pressureDensity isotropicDensity
        simp only [hdet_pos, ↓reduceIte, ← EReal.coe_add]
        congr 1
        have hfsq : ‖withThirdCol ξ a‖ ^ 2 = 2 * lam ^ 2 + t ^ 2 := by
          rw [frobenius_norm_withThirdCol_sq, frobenius_norm_sq_flatMat,
            colNorm_e3_smul, abs_of_pos ht]
        have hf4 : ‖withThirdCol ξ a‖ ^ 4 = (2 * lam ^ 2 + t ^ 2) ^ 2 := by
          rw [← hfsq]; ring
        rw [hf4, hdet]
  · have hminor : ∀ ζ : Mat32, ((1 / 12 * ‖ζ‖ ^ 4 + (-7 / 4) : ℝ) : EReal) ≤
        reducedDensity isotropicDensity ζ := by
      intro ζ
      refine le_iInf fun b => ?_
      unfold isotropicDensity
      split_ifs with hdb
      · rw [EReal.coe_le_coe_iff]
        have hfsq := frobenius_norm_withThirdCol_sq ζ b
        have hf4 : ‖ζ‖ ^ 4 ≤ ‖withThirdCol ζ b‖ ^ 4 := by
          have h1 : ‖ζ‖ ^ 2 ≤ ‖withThirdCol ζ b‖ ^ 2 := by
            rw [hfsq]; linarith [sq_nonneg (colNorm b)]
          have h2 := pow_le_pow_left₀ (sq_nonneg ‖ζ‖) h1 2
          linarith [show (‖ζ‖ ^ 2) ^ 2 = ‖ζ‖ ^ 4 by ring,
            show (‖withThirdCol ζ b‖ ^ 2) ^ 2 = ‖withThirdCol ζ b‖ ^ 4 by ring]
        have hinv : 0 < 1 / (withThirdCol ζ b).det := div_pos one_pos hdb
        linarith
      · exact le_top
    have hq := le_quasiconvexEnvelope_of_convexOn
      (continuous_affine_frobFour (1 / 12) (-7 / 4))
      (convexOn_affine_frobFour (1 / 12) (-7 / 4) (by norm_num)) hminor ξ
    have hf4 : ‖ξ‖ ^ 4 = 4 * lam ^ 4 := by
      have hsq := frobenius_norm_sq_flatMat lam
      nlinarith [show ‖ξ‖ ^ 4 = (‖ξ‖ ^ 2) ^ 2 by ring]
    have hval : 1 / 12 * ‖ξ‖ ^ 4 + (-7 / 4) = lo := by
      rw [hf4]; dsimp only [lo]; ring
    rwa [hval] at hq
  · have hdiff : hi - lo = -(3 / 4 * p ^ 2) * lam ^ 2 + t ^ 4 / 12 + 1 / (lam ^ 2 * t) := by
      dsimp only [hi, lo, t]
      have hπp : π = -p := by dsimp only [p]; ring
      rw [hπp]
      ring
    have hinv_le : 1 / (lam ^ 2 * t) ≤ 1 / t := by
      have hlam2 : 1 ≤ lam ^ 2 := one_le_pow₀ hlam_ge1
      have h1 : t ≤ lam ^ 2 * t := by nlinarith
      exact one_div_le_one_div_of_le ht h1
    have hlam_sq : (|M| + t ^ 4 / 12 + 1 / t + 1) / (3 / 4 * p ^ 2) < lam ^ 2 := by
      have h1 : Real.sqrt ((|M| + t ^ 4 / 12 + 1 / t + 1) / (3 / 4 * p ^ 2)) + 1 ≤ lam :=
        le_max_right _ _
      have hsr : 0 ≤ Real.sqrt ((|M| + t ^ 4 / 12 + 1 / t + 1) / (3 / 4 * p ^ 2)) :=
        Real.sqrt_nonneg _
      have hsq0 : Real.sqrt ((|M| + t ^ 4 / 12 + 1 / t + 1) / (3 / 4 * p ^ 2)) ^ 2 =
          (|M| + t ^ 4 / 12 + 1 / t + 1) / (3 / 4 * p ^ 2) :=
        Real.sq_sqrt (by positivity)
      nlinarith
    have hterm : |M| + t ^ 4 / 12 + 1 / t + 1 < 3 / 4 * p ^ 2 * lam ^ 2 := by
      have hpos : 0 < 3 / 4 * p ^ 2 := by positivity
      have := (div_lt_iff₀ hpos).mp hlam_sq
      linarith
    have hM_le : -|M| ≤ M := neg_abs_le M
    linarith

theorem not_kruzikRivaConjectureFor_isotropicDensity (π : ℝ) (hπ : π ≠ 0) :
    ¬ KruzikRivaConjectureFor isotropicDensity π := by
  rcases lt_or_gt_of_ne hπ with hneg | hpos
  · rintro ⟨c, hc⟩
    obtain ⟨ξ, hi, lo, hhi, hlo, hlt⟩ := isotropic_neg_pressure_divergence hneg c
    have h1 : (lo : EReal) + (c : EReal) ≤ (hi : EReal) := by
      calc
        (lo : EReal) + (c : EReal)
            ≤ quasiconvexEnvelope (reducedDensity isotropicDensity) ξ + (c : EReal) :=
          add_le_add hlo le_rfl
        _ = quasiconvexEnvelope (reducedDensity (pressureDensity isotropicDensity π)) ξ :=
          (hc ξ).symm
        _ ≤ quasiconvexCellEnvelope (reducedDensity (pressureDensity isotropicDensity π)) ξ :=
          quasiconvexEnvelope_le_quasiconvexCellEnvelope _ _
        _ ≤ (hi : EReal) := hhi
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    linarith
  · exact isotropic_not_const_shift_pos π hpos quasiconvexEnvelope
      (fun f h hc hcv hle ξ => le_quasiconvexEnvelope_of_convexOn hc hcv hle ξ)
      (fun f ξ _ => quasiconvexEnvelope_le ξ)

theorem not_kruzikRivaCellConjectureFor_isotropicDensity (π : ℝ) (hπ : π ≠ 0) :
    ¬ KruzikRivaCellConjectureFor isotropicDensity π := by
  rcases lt_or_gt_of_ne hπ with hneg | hpos
  · rintro ⟨c, hc⟩
    obtain ⟨ξ, hi, lo, hhi, hlo, hlt⟩ := isotropic_neg_pressure_divergence hneg c
    have h1 : (lo : EReal) + (c : EReal) ≤ (hi : EReal) := by
      calc
        (lo : EReal) + (c : EReal)
            ≤ quasiconvexEnvelope (reducedDensity isotropicDensity) ξ + (c : EReal) :=
          add_le_add hlo le_rfl
        _ ≤ quasiconvexCellEnvelope (reducedDensity isotropicDensity) ξ + (c : EReal) :=
          add_le_add (quasiconvexEnvelope_le_quasiconvexCellEnvelope _ _) le_rfl
        _ = quasiconvexCellEnvelope (reducedDensity (pressureDensity isotropicDensity π)) ξ :=
          (hc ξ).symm
        _ ≤ (hi : EReal) := hhi
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    linarith
  · exact isotropic_not_const_shift_pos π hpos quasiconvexCellEnvelope
      (fun f h hc hcv hle ξ =>
        (le_quasiconvexEnvelope_of_convexOn hc hcv hle ξ).trans
          (quasiconvexEnvelope_le_quasiconvexCellEnvelope f ξ))
      (fun f ξ hbot => quasiconvexCellEnvelope_le hbot)

lemma isotropic_affine_minorant {π u : ℝ} (hu0 : 0 < u) (_hu1 : u < 1)
    {M : ℝ} (hM : ∀ t : ℝ, 0 < t → M ≤ (2 * u + u ^ 2) / 4 * t ^ 4 + 1 / t ^ 3 + π * t ^ 3 - 7 / 4)
    (ζ : Mat32) :
    (((1 - u ^ 3) / 12 * ‖ζ‖ ^ 4 + M : ℝ) : EReal) ≤
      reducedDensity (pressureDensity isotropicDensity π) ζ := by
  refine le_iInf fun a => ?_
  unfold pressureDensity isotropicDensity
  split_ifs with hdet
  · rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    set s : ℝ := ‖ζ‖ ^ 2
    set z2 : ℝ := colNorm a ^ 2
    set d : ℝ := (withThirdCol ζ a).det
    set t : ℝ := d ^ ((1 : ℝ) / 3)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hdet _
    have ht3 : t ^ 3 = d := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdet)]; norm_num
    have hs_pos : 0 < s := by
      have hhad : d ≤ colNorm (col0 ζ) * colNorm (col1 ζ) * colNorm a :=
        (le_abs_self _).trans (abs_det_withThirdCol_le ζ a)
      have hfsq := frobenius_norm_sq_mat32 ζ
      by_contra hle
      have h0 : colNorm (col0 ζ) = 0 := by
        nlinarith [sq_nonneg (colNorm (col0 ζ)), sq_nonneg (colNorm (col1 ζ))]
      rw [h0] at hhad
      linarith
    have hz2_lo : 4 * d ^ 2 / s ^ 2 ≤ z2 := by
      have hhad : d ≤ colNorm (col0 ζ) * colNorm (col1 ζ) * colNorm a :=
        (le_abs_self _).trans (abs_det_withThirdCol_le ζ a)
      have hfsq := frobenius_norm_sq_mat32 ζ
      have hxy : 2 * (colNorm (col0 ζ) * colNorm (col1 ζ)) ≤ s := by
        nlinarith [sq_nonneg (colNorm (col0 ζ) - colNorm (col1 ζ))]
      have h2d : 2 * d ≤ s * colNorm a := by
        have := mul_le_mul_of_nonneg_right hxy (colNorm_nonneg a)
        linarith
      have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ 2 * d) h2d 2
      have h4 : 4 * d ^ 2 ≤ s ^ 2 * z2 := by
        dsimp only [z2]
        nlinarith [show (2 * d) ^ 2 = 4 * d ^ 2 by ring,
          show (s * colNorm a) ^ 2 = s ^ 2 * colNorm a ^ 2 by ring]
      rw [div_le_iff₀ (pow_pos hs_pos 2)]
      linarith
    have hpoly1 : 6 * u * t ^ 4 ≤ u ^ 3 / 2 * s ^ 2 + 8 * t ^ 6 / s := by
      have hdiff : u ^ 3 / 2 * s ^ 2 + 8 * t ^ 6 / s - 6 * u * t ^ 4 =
          (u * s - 2 * t ^ 2) ^ 2 * (u * s + 4 * t ^ 2) / (2 * s) := by
        field_simp
        ring
      have hnn : 0 ≤ (u * s - 2 * t ^ 2) ^ 2 * (u * s + 4 * t ^ 2) / (2 * s) := by positivity
      linarith
    have hpoly2 : 3 * u ^ 2 * t ^ 4 ≤ u ^ 3 / 2 * s ^ 2 + 16 * t ^ 12 / s ^ 4 := by
      have hdiff : u ^ 3 / 2 * s ^ 2 + 16 * t ^ 12 / s ^ 4 - 3 * u ^ 2 * t ^ 4 =
          (u * s ^ 2 - 4 * t ^ 4) ^ 2 * (u * s ^ 2 + 2 * t ^ 4) / (2 * s ^ 4) := by
        field_simp
        ring
      have hnn : 0 ≤ (u * s ^ 2 - 4 * t ^ 4) ^ 2 * (u * s ^ 2 + 2 * t ^ 4) / (2 * s ^ 4) := by
        positivity
      linarith
    have hf4_lo : (s + 4 * d ^ 2 / s ^ 2) ^ 2 ≤ ‖withThirdCol ζ a‖ ^ 4 := by
      have h1 : s + 4 * d ^ 2 / s ^ 2 ≤ ‖withThirdCol ζ a‖ ^ 2 := by
        rw [frobenius_norm_withThirdCol_sq]
        dsimp only [s, z2] at *
        linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      linarith [show (‖withThirdCol ζ a‖ ^ 2) ^ 2 = ‖withThirdCol ζ a‖ ^ 4 by ring]
    have hexp : (s + 4 * d ^ 2 / s ^ 2) ^ 2 = s ^ 2 + 8 * t ^ 6 / s + 16 * t ^ 12 / s ^ 4 := by
      rw [← ht3]
      field_simp
      ring
    have hf4_bound : (1 - u ^ 3) / 12 * ‖ζ‖ ^ 4 + (2 * u + u ^ 2) / 4 * t ^ 4 ≤
        ‖withThirdCol ζ a‖ ^ 4 / 12 := by
      have hs4 : s ^ 2 = ‖ζ‖ ^ 4 := by dsimp only [s]; ring
      rw [hexp] at hf4_lo
      linarith
    have hMt := hM t ht_pos
    rw [← ht3]
    linarith
  · rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top

lemma radial_cubic_quartic_min {a π : ℝ} (ha : 0 < a) (hπ : 0 < π) (hroot_pos : 3 < a + 3 * π) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ a * γ ^ 7 + 3 * π * γ ^ 6 = 3 ∧
      ∀ t : ℝ, 0 < t →
        a / 4 * γ ^ 4 + 1 / γ ^ 3 + π * γ ^ 3 ≤ a / 4 * t ^ 4 + 1 / t ^ 3 + π * t ^ 3 := by
  let P : ℝ → ℝ := fun t => a * t ^ 7 + 3 * π * t ^ 6 - 3
  have hP_cont : ContinuousOn P (Icc 0 1) := by
    unfold P; fun_prop
  have hP0 : P 0 = -3 := by simp [P]
  have hP1 : 0 < P 1 := by simp [P]; linarith
  have h0_mem : (0 : ℝ) ∈ Icc (P 0) (P 1) := ⟨by linarith, le_of_lt hP1⟩
  obtain ⟨γ, ⟨hγ0, hγ1⟩, hPγ⟩ := intermediate_value_Icc zero_le_one hP_cont h0_mem
  have hγ_pos : 0 < γ := by
    by_contra hle
    have : γ = 0 := le_antisymm (not_lt.mp hle) hγ0
    rw [this, hP0] at hPγ
    norm_num at hPγ
  have hγ_lt1 : γ < 1 := by
    by_contra hge
    have : γ = 1 := le_antisymm hγ1 (not_lt.mp hge)
    rw [this] at hPγ
    linarith
  have hroot : a * γ ^ 7 + 3 * π * γ ^ 6 = 3 := by dsimp only [P] at hPγ; linarith
  refine ⟨γ, hγ_pos, hγ_lt1, hroot, fun t ht => ?_⟩
  have h1 : (1 : ℝ) = a / 3 * γ ^ 7 + π * γ ^ 6 := by linarith
  have hdiff :
      (a / 4 * t ^ 4 + 1 / t ^ 3 + π * t ^ 3) - (a / 4 * γ ^ 4 + 1 / γ ^ 3 + π * γ ^ 3) =
        a * γ ^ 7 / (12 * t ^ 3) * (3 * (t / γ) ^ 7 - 7 * (t / γ) ^ 3 + 4) +
          π * (t ^ 3 - γ ^ 3) ^ 2 / t ^ 3 := by
    calc
      (a / 4 * t ^ 4 + 1 / t ^ 3 + π * t ^ 3) - (a / 4 * γ ^ 4 + 1 / γ ^ 3 + π * γ ^ 3)
          = a / 4 * (t ^ 4 - γ ^ 4) + (a / 3 * γ ^ 7 + π * γ ^ 6) * (1 / t ^ 3 - 1 / γ ^ 3) +
              π * (t ^ 3 - γ ^ 3) := by
            rw [← h1]; ring
      _ = a * γ ^ 7 / (12 * t ^ 3) * (3 * (t / γ) ^ 7 - 7 * (t / γ) ^ 3 + 4) +
            π * (t ^ 3 - γ ^ 3) ^ 2 / t ^ 3 := by
          field_simp
          ring
  have hfac := poly_seven_factor (t / γ)
  have hpoly_nn : 0 ≤ 3 * (t / γ) ^ 7 - 7 * (t / γ) ^ 3 + 4 := by
    rw [hfac]
    have hq : 0 < t / γ := div_pos ht hγ_pos
    positivity
  have hterm1 : 0 ≤ a * γ ^ 7 / (12 * t ^ 3) * (3 * (t / γ) ^ 7 - 7 * (t / γ) ^ 3 + 4) := by
    positivity
  have hterm2 : 0 ≤ π * (t ^ 3 - γ ^ 3) ^ 2 / t ^ 3 := by positivity
  linarith

theorem isotropic_identity_minimizes_zero {S : Set (ℝ × ℝ)}
    (hSm : MeasurableSet S) (hS_fin : volume S < ⊤) :
    IsGradMembraneMinimizer isotropicDensity 0 S (gradMatrix (flatEmbedding 1)) ∧
    IsMembraneMinimizer isotropicDensity 0 S (flatEmbedding 1) ∧
    IsGradMembraneCellMinimizer isotropicDensity 0 S (gradMatrix (flatEmbedding 1)) ∧
    IsMembraneCellMinimizer isotropicDensity 0 S (flatEmbedding 1) := by
  have h0_eq : pressureDensity isotropicDensity 0 = isotropicDensity := by
    ext F; unfold pressureDensity isotropicDensity; split_ifs <;> simp
  have hlo_all : ∀ ζ : Mat32, (0 : EReal) ≤
      quasiconvexEnvelope (reducedDensity isotropicDensity) ζ := fun ζ =>
    le_quasiconvexEnvelope_of_convexOn continuous_const (convexOn_const 0 convex_univ)
      (fun η => le_iInf fun a => isotropic_stressFree.1 _) ζ
  let a1 : Fin 3 → ℝ := fun i => if i = 2 then 1 else 0
  have hhi_1 : reducedDensity isotropicDensity (flatMat 1) ≤ (0 : EReal) := by
    refine (iInf_le _ a1).trans ?_
    have hmem : withThirdCol (flatMat 1) a1 = (1 : Mat33) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [withThirdCol, flatMat, a1]
    rw [hmem]
    exact le_of_eq (isotropic_stressFree.2 1 |>.mpr (Submonoid.one_mem _))
  have hnbot : reducedDensity isotropicDensity (flatMat 1) ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (le_iInf fun a => isotropic_stressFree.1 _))
  have hmid := quasiconvexEnvelope_le_quasiconvexCellEnvelope (reducedDensity isotropicDensity) (flatMat 1)
  have hcell_hi := (quasiconvexCellEnvelope_le hnbot).trans hhi_1
  have hq0 : quasiconvexEnvelope (reducedDensity isotropicDensity) (flatMat 1) = (0 : EReal) :=
    le_antisymm (hmid.trans hcell_hi) (hlo_all (flatMat 1))
  have hc0 : quasiconvexCellEnvelope (reducedDensity isotropicDensity) (flatMat 1) = (0 : EReal) :=
    le_antisymm hcell_hi ((hlo_all (flatMat 1)).trans hmid)
  have hminG : IsGradMembraneMinimizer isotropicDensity 0 S (gradMatrix (flatEmbedding 1)) := by
    intro G
    unfold membraneEnergyOfGrad
    simp only [h0_eq, gradMatrix_flatEmbedding, hq0]
    rw [show (fun _ : ℝ × ℝ => (0 : EReal)) = fun _ => ((0 : ℝ) : EReal) from rfl,
      setIntegralEReal_const_eq 0 hS_fin]
    simpa [zero_mul] using le_setIntegralEReal_of_forall_le hS_fin (fun x _ => hlo_all (G x)) hSm
  have hminC : IsGradMembraneCellMinimizer isotropicDensity 0 S (gradMatrix (flatEmbedding 1)) := by
    intro G
    unfold membraneCellEnergyOfGrad
    simp only [h0_eq, gradMatrix_flatEmbedding, hc0]
    rw [show (fun _ : ℝ × ℝ => (0 : EReal)) = fun _ => ((0 : ℝ) : EReal) from rfl,
      setIntegralEReal_const_eq 0 hS_fin]
    simpa [zero_mul] using le_setIntegralEReal_of_forall_le hS_fin
      (fun x _ => (hlo_all (G x)).trans (quasiconvexEnvelope_le_quasiconvexCellEnvelope _ _)) hSm
  exact ⟨hminG, fun y => hminG (gradMatrix y), hminC, fun y => hminC (gradMatrix y)⟩

theorem isotropic_identity_not_minimizer_pos {π : ℝ} (hπ : 0 < π) {S : Set (ℝ × ℝ)}
    (hSm : MeasurableSet S) (hS_pos : 0 < volume S) (hS_fin : volume S < ⊤) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      membraneEnergy isotropicDensity π S (flatEmbedding γ) <
        membraneEnergy isotropicDensity π S (flatEmbedding 1) ∧
      membraneCellEnergy isotropicDensity π S (flatEmbedding γ) <
        membraneCellEnergy isotropicDensity π S (flatEmbedding 1) ∧
      ¬ IsMembraneMinimizer isotropicDensity π S (flatEmbedding 1) ∧
      ¬ IsMembraneCellMinimizer isotropicDensity π S (flatEmbedding 1) := by
  have hS_toReal_pos : 0 < (volume S).toReal :=
    ENNReal.toReal_pos (ne_of_gt hS_pos) (ne_of_lt hS_fin)
  have hcont_r : Continuous (fun r : ℝ => 3 * r ^ 7 + 3 * π * r ^ 6) := by fun_prop
  have hgt_at_1 : (3 : ℝ) < 3 * (1 : ℝ) ^ 7 + 3 * π * (1 : ℝ) ^ 6 := by linarith
  have hev_r : ∀ᶠ r in 𝓝[<] (1 : ℝ), 3 < 3 * r ^ 7 + 3 * π * r ^ 6 :=
    hcont_r.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds hgt_at_1)
  have hpos_r : ∀ᶠ r in 𝓝[<] (1 : ℝ), (0 : ℝ) < r :=
    nhdsWithin_le_nhds (lt_mem_nhds one_pos)
  have hlt1_r : ∀ᶠ r in 𝓝[<] (1 : ℝ), r < 1 := self_mem_nhdsWithin
  obtain ⟨r, hr_gt, hr_pos, hr_lt1⟩ := (hev_r.and (hpos_r.and hlt1_r)).exists
  have hcont_u1 : Continuous (fun u : ℝ => (2 * u + u ^ 2) * r ^ 7 + 3 * π * r ^ 6) := by fun_prop
  have hcont_u2 : Continuous (fun u : ℝ => 4 * (1 + u + u ^ 2) - 3 * (3 + u) * r ^ 4) := by fun_prop
  have hu1_at1 : (3 : ℝ) < (2 * (1 : ℝ) + (1 : ℝ) ^ 2) * r ^ 7 + 3 * π * r ^ 6 := by linarith
  have hr4_lt1 : r ^ 4 < 1 := pow_lt_one₀ (le_of_lt hr_pos) hr_lt1 (by norm_num : 4 ≠ 0)
  have hu2_at1 : (0 : ℝ) < 4 * (1 + (1 : ℝ) + (1 : ℝ) ^ 2) - 3 * (3 + (1 : ℝ)) * r ^ 4 := by
    linarith
  have hev_u1 : ∀ᶠ u in 𝓝[<] (1 : ℝ), 3 < (2 * u + u ^ 2) * r ^ 7 + 3 * π * r ^ 6 :=
    hcont_u1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds hu1_at1)
  have hev_u2 : ∀ᶠ u in 𝓝[<] (1 : ℝ), 0 < 4 * (1 + u + u ^ 2) - 3 * (3 + u) * r ^ 4 :=
    hcont_u2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds hu2_at1)
  have hpos_u : ∀ᶠ u in 𝓝[<] (1 : ℝ), (0 : ℝ) < u := nhdsWithin_le_nhds (lt_mem_nhds one_pos)
  have hlt1_u : ∀ᶠ u in 𝓝[<] (1 : ℝ), u < 1 := self_mem_nhdsWithin
  obtain ⟨u, hu_ineq1, hu_ineq2, hu_pos, hu_lt1⟩ :=
    (hev_u1.and (hev_u2.and (hpos_u.and hlt1_u))).exists
  have ha_pos : 0 < 2 * u + u ^ 2 := by positivity
  have hroot_gt : 3 < (2 * u + u ^ 2) + 3 * π := by
    have hr7 : r ^ 7 < 1 := pow_lt_one₀ (le_of_lt hr_pos) hr_lt1 (by norm_num : 7 ≠ 0)
    have hr6 : r ^ 6 < 1 := pow_lt_one₀ (le_of_lt hr_pos) hr_lt1 (by norm_num : 6 ≠ 0)
    nlinarith
  obtain ⟨γ, hγ_pos, hγ_lt1, hroot, hmin⟩ := radial_cubic_quartic_min ha_pos hπ hroot_gt
  have hγ_lt_r : γ < r := by
    by_contra hge
    have hr_le : r ≤ γ := not_lt.mp hge
    have h7 : r ^ 7 ≤ γ ^ 7 := pow_le_pow_left₀ (le_of_lt hr_pos) hr_le 7
    have h6 : r ^ 6 ≤ γ ^ 6 := pow_le_pow_left₀ (le_of_lt hr_pos) hr_le 6
    nlinarith
  have hγ4_lt : γ ^ 4 < r ^ 4 := pow_lt_pow_left₀ hγ_lt_r (le_of_lt hγ_pos) (by norm_num : 4 ≠ 0)
  let M : ℝ := (2 * u + u ^ 2) / 4 * γ ^ 4 + 1 / γ ^ 3 + π * γ ^ 3 - 7 / 4
  let L : ℝ := (1 - u ^ 3) / 3 + M
  let U : ℝ := 3 / 4 * γ ^ 4 + 1 / γ ^ 3 + π * γ ^ 3 - 7 / 4
  have hU_lt_L : U < L := by
    have hdiff : L - U = (1 - u) / 12 * (4 * (1 + u + u ^ 2) - 3 * (3 + u) * γ ^ 4) := by
      dsimp only [L, M, U]; ring
    have h1u : 0 < 1 - u := by linarith
    have hbr : 0 < 4 * (1 + u + u ^ 2) - 3 * (3 + u) * γ ^ 4 := by nlinarith
    have : 0 < L - U := by rw [hdiff]; positivity
    linarith
  have hL_le : (L : EReal) ≤
      quasiconvexEnvelope (reducedDensity (pressureDensity isotropicDensity π)) (flatMat 1) := by
    have hmin_sub : ∀ t : ℝ, 0 < t →
        M ≤ (2 * u + u ^ 2) / 4 * t ^ 4 + 1 / t ^ 3 + π * t ^ 3 - 7 / 4 := fun t ht => by
      dsimp only [M]; linarith [hmin t ht]
    have hq := le_quasiconvexEnvelope_of_convexOn
      (continuous_affine_frobFour ((1 - u ^ 3) / 12) M)
      (convexOn_affine_frobFour ((1 - u ^ 3) / 12) M
        (by nlinarith [pow_lt_one₀ (le_of_lt hu_pos) hu_lt1 (by norm_num : 3 ≠ 0)]))
      (isotropic_affine_minorant hu_pos hu_lt1 hmin_sub) (flatMat 1)
    have hf4 : ‖flatMat 1‖ ^ 4 = 4 := by
      have hsq := frobenius_norm_sq_flatMat 1
      nlinarith [show ‖flatMat 1‖ ^ 4 = (‖flatMat 1‖ ^ 2) ^ 2 by ring]
    have hval : (1 - u ^ 3) / 12 * ‖flatMat 1‖ ^ 4 + M = L := by
      rw [hf4]; dsimp only [L]; ring
    rwa [hval] at hq
  let aγ : Fin 3 → ℝ := fun i => if i = 2 then γ else 0
  have hU_ge_red : reducedDensity (pressureDensity isotropicDensity π) (flatMat γ) ≤ (U : EReal) := by
    refine (iInf_le _ aγ).trans ?_
    have hdet : (withThirdCol (flatMat γ) aγ).det = γ ^ 3 := by
      have h1 := det_withThirdCol_flatMat γ γ
      have h2 : γ ^ 2 * γ = γ ^ 3 := by ring
      simpa [aγ, h2] using h1
    have hfsq : ‖withThirdCol (flatMat γ) aγ‖ ^ 2 = 3 * γ ^ 2 := by
      rw [frobenius_norm_withThirdCol_sq, frobenius_norm_sq_flatMat,
        colNorm_e3_smul, abs_of_pos hγ_pos]
      ring
    have hf4 : ‖withThirdCol (flatMat γ) aγ‖ ^ 4 = 9 * γ ^ 4 := by
      nlinarith [show ‖withThirdCol (flatMat γ) aγ‖ ^ 4 =
        (‖withThirdCol (flatMat γ) aγ‖ ^ 2) ^ 2 by ring]
    unfold pressureDensity isotropicDensity
    rw [hdet, hf4]
    have hγ3_pos : 0 < γ ^ 3 := pow_pos hγ_pos 3
    simp only [hγ3_pos, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff]
    dsimp only [U]; linarith
  have hlo_const : ∀ ζ : Mat32, (M : EReal) ≤
      reducedDensity (pressureDensity isotropicDensity π) ζ := by
    intro ζ
    have h := isotropic_affine_minorant (π := π) (M := M) hu_pos hu_lt1
      (fun t ht => by dsimp only [M]; linarith [hmin t ht]) ζ
    have hnn : 0 ≤ (1 - u ^ 3) / 12 * ‖ζ‖ ^ 4 := by
      have : 0 ≤ 1 - u ^ 3 := by
        nlinarith [pow_lt_one₀ (le_of_lt hu_pos) hu_lt1 (by norm_num : 3 ≠ 0)]
      positivity
    exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans h
  have hnbot_γ : reducedDensity (pressureDensity isotropicDensity π) (flatMat γ) ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe M) (hlo_const (flatMat γ)))
  have hq_γ_lo : (M : EReal) ≤
      quasiconvexEnvelope (reducedDensity (pressureDensity isotropicDensity π)) (flatMat γ) :=
    le_quasiconvexEnvelope_of_convexOn continuous_const (convexOn_const M convex_univ) hlo_const _
  have hc_γ_hi : quasiconvexCellEnvelope (reducedDensity (pressureDensity isotropicDensity π)) (flatMat γ) ≤
      (U : EReal) := (quasiconvexCellEnvelope_le hnbot_γ).trans hU_ge_red
  have hq_γ_hi : quasiconvexEnvelope (reducedDensity (pressureDensity isotropicDensity π)) (flatMat γ) ≤
      (U : EReal) := (quasiconvexEnvelope_le_quasiconvexCellEnvelope _ _).trans hc_γ_hi
  have hEγ_le : membraneEnergy isotropicDensity π S (flatEmbedding γ) ≤
      ((U * (volume S).toReal : ℝ) : EReal) := by
    unfold membraneEnergy membraneEnergyOfGrad
    simp only [gradMatrix_flatEmbedding]
    set q := quasiconvexEnvelope (reducedDensity (pressureDensity isotropicDensity π)) (flatMat γ)
    have hq_ntop : q ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hq_γ_hi (EReal.coe_lt_top U))
    have hq_nbot : q ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe M) hq_γ_lo)
    have hq_eq : q = ((q.toReal : ℝ) : EReal) := (EReal.coe_toReal hq_ntop hq_nbot).symm
    have hq_leU : q.toReal ≤ U := by
      rw [hq_eq, EReal.coe_le_coe_iff] at hq_γ_hi; exact hq_γ_hi
    rw [hq_eq, setIntegralEReal_const_eq q.toReal hS_fin, EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_right hq_leU (le_of_lt hS_toReal_pos)
  have hCγ_le : membraneCellEnergy isotropicDensity π S (flatEmbedding γ) ≤
      ((U * (volume S).toReal : ℝ) : EReal) := by
    unfold membraneCellEnergy membraneCellEnergyOfGrad
    simp only [gradMatrix_flatEmbedding]
    set q := quasiconvexCellEnvelope (reducedDensity (pressureDensity isotropicDensity π)) (flatMat γ)
    have hq_ntop : q ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hc_γ_hi (EReal.coe_lt_top U))
    have hq_nbot : q ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe M)
      (hq_γ_lo.trans (quasiconvexEnvelope_le_quasiconvexCellEnvelope _ _)))
    have hq_eq : q = ((q.toReal : ℝ) : EReal) := (EReal.coe_toReal hq_ntop hq_nbot).symm
    have hq_leU : q.toReal ≤ U := by
      rw [hq_eq, EReal.coe_le_coe_iff] at hc_γ_hi; exact hc_γ_hi
    rw [hq_eq, setIntegralEReal_const_eq q.toReal hS_fin, EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_right hq_leU (le_of_lt hS_toReal_pos)
  have hE1_ge : ((L * (volume S).toReal : ℝ) : EReal) ≤
      membraneEnergy isotropicDensity π S (flatEmbedding 1) := by
    unfold membraneEnergy membraneEnergyOfGrad
    simp only [gradMatrix_flatEmbedding]
    exact le_setIntegralEReal_of_forall_le hS_fin (fun _ _ => hL_le) hSm
  have hC1_ge : ((L * (volume S).toReal : ℝ) : EReal) ≤
      membraneCellEnergy isotropicDensity π S (flatEmbedding 1) := by
    unfold membraneCellEnergy membraneCellEnergyOfGrad
    simp only [gradMatrix_flatEmbedding]
    exact le_setIntegralEReal_of_forall_le hS_fin
      (fun _ _ => hL_le.trans (quasiconvexEnvelope_le_quasiconvexCellEnvelope _ _)) hSm
  have hlt : ((U * (volume S).toReal : ℝ) : EReal) < ((L * (volume S).toReal : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr (mul_lt_mul_of_pos_right hU_lt_L hS_toReal_pos)
  have hltE : membraneEnergy isotropicDensity π S (flatEmbedding γ) <
      membraneEnergy isotropicDensity π S (flatEmbedding 1) :=
    lt_of_le_of_lt hEγ_le (lt_of_lt_of_le hlt hE1_ge)
  have hltC : membraneCellEnergy isotropicDensity π S (flatEmbedding γ) <
      membraneCellEnergy isotropicDensity π S (flatEmbedding 1) :=
    lt_of_le_of_lt hCγ_le (lt_of_lt_of_le hlt hC1_ge)
  exact ⟨γ, hγ_pos, hγ_lt1, hltE, hltC,
    fun hmin1 => not_lt_of_ge (hmin1 (flatEmbedding γ)) hltE,
    fun hmin1 => not_lt_of_ge (hmin1 (flatEmbedding γ)) hltC⟩

theorem isotropic_scaled_minimizes_neg_not_zero {π : ℝ} (hπ : π < 0) {S : Set (ℝ × ℝ)}
    (hSm : MeasurableSet S) (hS_pos : 0 < volume S) (hS_fin : volume S < ⊤) :
    ∃ γ : ℝ, 1 < γ ∧
      IsGradMembraneMinimizer isotropicDensity π S (gradMatrix (flatEmbedding γ)) ∧
      IsGradMembraneCellMinimizer isotropicDensity π S (gradMatrix (flatEmbedding γ)) ∧
      membraneEnergy isotropicDensity 0 S (flatEmbedding 1) <
        membraneEnergy isotropicDensity 0 S (flatEmbedding γ) ∧
      membraneCellEnergy isotropicDensity 0 S (flatEmbedding 1) <
        membraneCellEnergy isotropicDensity 0 S (flatEmbedding γ) ∧
      ¬ IsMembraneMinimizer isotropicDensity 0 S (flatEmbedding γ) ∧
      ¬ IsMembraneCellMinimizer isotropicDensity 0 S (flatEmbedding γ) := by
  have hS_toReal_pos : 0 < (volume S).toReal :=
    ENNReal.toReal_pos (ne_of_gt hS_pos) (ne_of_lt hS_fin)
  let p : ℝ := -π
  have hp : 0 < p := neg_pos.mpr hπ
  let Q : ℝ → ℝ := fun t => t ^ 7 - p * t ^ 6 - 1
  have hQ_cont : ContinuousOn Q (Icc 1 (p + 1)) := by unfold Q; fun_prop
  have hQ1 : Q 1 = -p := by simp [Q]
  have hQhi : 0 < Q (p + 1) := by
    have h1 : Q (p + 1) = (p + 1) ^ 6 - 1 := by dsimp only [Q]; ring
    have hgt : (1 : ℝ) < (p + 1) ^ 6 := one_lt_pow₀ (by linarith) (by norm_num)
    linarith
  have h0_mem : (0 : ℝ) ∈ Icc (Q 1) (Q (p + 1)) := ⟨by linarith, le_of_lt hQhi⟩
  obtain ⟨γ, ⟨hγ_ge1, _⟩, hQγ⟩ := intermediate_value_Icc (by linarith : (1 : ℝ) ≤ p + 1) hQ_cont h0_mem
  have hγ_gt1 : 1 < γ := by
    by_contra hle
    have : γ = 1 := le_antisymm (not_lt.mp hle) hγ_ge1
    rw [this, hQ1] at hQγ
    linarith
  have hγ_pos : 0 < γ := lt_trans one_pos hγ_gt1
  have hp_eq : p = (γ ^ 7 - 1) / γ ^ 6 := by
    have h1 : γ ^ 7 - p * γ ^ 6 = 1 := by dsimp only [Q] at hQγ; linarith
    field_simp
    linarith
  have hrad_min : ∀ t : ℝ, 0 < t →
      3 / 4 * γ ^ 4 + 1 / γ ^ 3 + π * γ ^ 3 - 7 / 4 ≤
        3 / 4 * t ^ 4 + 1 / t ^ 3 + π * t ^ 3 - 7 / 4 := by
    intro t ht
    have hπp : π = -p := by dsimp only [p]; ring
    rw [hπp, hp_eq]
    have hdiff :
        (3 / 4 * t ^ 4 + 1 / t ^ 3 + -((γ ^ 7 - 1) / γ ^ 6) * t ^ 3 - 7 / 4) -
        (3 / 4 * γ ^ 4 + 1 / γ ^ 3 + -((γ ^ 7 - 1) / γ ^ 6) * γ ^ 3 - 7 / 4) =
          (t - γ) ^ 2 * (3 * t ^ 2 + 2 * γ * t + γ ^ 2) / 4 +
            (t ^ 3 - γ ^ 3) ^ 2 / (γ ^ 6 * t ^ 3) := by
      field_simp
      ring
    have hnn1 : 0 ≤ (t - γ) ^ 2 * (3 * t ^ 2 + 2 * γ * t + γ ^ 2) / 4 := by positivity
    have hnn2 : 0 ≤ (t ^ 3 - γ ^ 3) ^ 2 / (γ ^ 6 * t ^ 3) := by positivity
    linarith
  let mπ : ℝ := 3 / 4 * γ ^ 4 + 1 / γ ^ 3 + π * γ ^ 3 - 7 / 4
  have hlo_all_F : ∀ F : Mat33, (mπ : EReal) ≤ pressureDensity isotropicDensity π F := by
    intro F
    unfold pressureDensity isotropicDensity
    split_ifs with hdet
    · rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have hf4 := frob_four_ge_nine_det_rpow F hdet
      set t : ℝ := F.det ^ ((1 : ℝ) / 3)
      have ht_pos : 0 < t := Real.rpow_pos_of_pos hdet _
      have ht3 : t ^ 3 = F.det := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdet)]; norm_num
      have ht4 : t ^ 4 = F.det ^ ((4 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hdet)]; norm_num
      have hm := hrad_min t ht_pos
      rw [← ht4] at hf4
      rw [← ht3]
      dsimp only [mπ]
      linarith
    · rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  have hq_lo_all : ∀ ζ : Mat32, (mπ : EReal) ≤
      quasiconvexEnvelope (reducedDensity (pressureDensity isotropicDensity π)) ζ := fun ζ =>
    le_quasiconvexEnvelope_of_convexOn continuous_const (convexOn_const mπ convex_univ)
      (fun η => le_iInf fun a => hlo_all_F _) ζ
  let aγ : Fin 3 → ℝ := fun i => if i = 2 then γ else 0
  have hhi_red : reducedDensity (pressureDensity isotropicDensity π) (flatMat γ) ≤ (mπ : EReal) := by
    refine (iInf_le _ aγ).trans ?_
    have hdet : (withThirdCol (flatMat γ) aγ).det = γ ^ 3 := by
      have h1 := det_withThirdCol_flatMat γ γ
      have h2 : γ ^ 2 * γ = γ ^ 3 := by ring
      simpa [aγ, h2] using h1
    have hfsq : ‖withThirdCol (flatMat γ) aγ‖ ^ 2 = 3 * γ ^ 2 := by
      rw [frobenius_norm_withThirdCol_sq, frobenius_norm_sq_flatMat,
        colNorm_e3_smul, abs_of_pos hγ_pos]
      ring
    have hf4 : ‖withThirdCol (flatMat γ) aγ‖ ^ 4 = 9 * γ ^ 4 := by
      nlinarith [show ‖withThirdCol (flatMat γ) aγ‖ ^ 4 =
        (‖withThirdCol (flatMat γ) aγ‖ ^ 2) ^ 2 by ring]
    unfold pressureDensity isotropicDensity
    rw [hdet, hf4]
    have hγ3_pos : 0 < γ ^ 3 := pow_pos hγ_pos 3
    simp only [hγ3_pos, ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff]
    dsimp only [mπ]; linarith
  have hnbot_γ : reducedDensity (pressureDensity isotropicDensity π) (flatMat γ) ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe mπ) (le_iInf fun a => hlo_all_F _))
  have hmid := quasiconvexEnvelope_le_quasiconvexCellEnvelope
    (reducedDensity (pressureDensity isotropicDensity π)) (flatMat γ)
  have hc_hi := (quasiconvexCellEnvelope_le hnbot_γ).trans hhi_red
  have hq_eq : quasiconvexEnvelope (reducedDensity (pressureDensity isotropicDensity π)) (flatMat γ) =
      (mπ : EReal) := le_antisymm (hmid.trans hc_hi) (hq_lo_all (flatMat γ))
  have hc_eq : quasiconvexCellEnvelope (reducedDensity (pressureDensity isotropicDensity π)) (flatMat γ) =
      (mπ : EReal) := le_antisymm hc_hi ((hq_lo_all (flatMat γ)).trans hmid)
  have hminG : IsGradMembraneMinimizer isotropicDensity π S (gradMatrix (flatEmbedding γ)) := by
    intro G
    unfold membraneEnergyOfGrad
    simp only [gradMatrix_flatEmbedding, hq_eq]
    rw [setIntegralEReal_const_eq mπ hS_fin]
    exact le_setIntegralEReal_of_forall_le hS_fin (fun x _ => hq_lo_all (G x)) hSm
  have hminC : IsGradMembraneCellMinimizer isotropicDensity π S (gradMatrix (flatEmbedding γ)) := by
    intro G
    unfold membraneCellEnergyOfGrad
    simp only [gradMatrix_flatEmbedding, hc_eq]
    rw [setIntegralEReal_const_eq mπ hS_fin]
    exact le_setIntegralEReal_of_forall_le hS_fin
      (fun x _ => (hq_lo_all (G x)).trans (quasiconvexEnvelope_le_quasiconvexCellEnvelope _ _)) hSm
  let H : ℝ → ℝ := fun s =>
    let u := Real.sqrt (1 + 3 * s ^ 7) - 1
    (1 + u + u ^ 2) / (2 + Real.sqrt (1 + 3 * s ^ 7)) *
      (1 + s + s ^ 2 + s ^ 3 + s ^ 4 + s ^ 5 + s ^ 6) * γ ^ 4 -
      7 / 4 * (1 + s + s ^ 2)
  have hH_cont : ContinuousAt H 1 := by
    have hsq_cont : Continuous (fun s : ℝ => Real.sqrt (1 + 3 * s ^ 7)) :=
      Real.continuous_sqrt.comp (by fun_prop)
    have hden_ne : (2 : ℝ) + Real.sqrt (1 + 3 * (1 : ℝ) ^ 7) ≠ 0 := by
      have : 0 ≤ Real.sqrt (1 + 3 * (1 : ℝ) ^ 7) := Real.sqrt_nonneg _
      linarith
    have hu_cont : Continuous (fun s : ℝ => Real.sqrt (1 + 3 * s ^ 7) - 1) :=
      hsq_cont.sub continuous_const
    have hnum_cont : Continuous (fun s : ℝ => 1 + (Real.sqrt (1 + 3 * s ^ 7) - 1) +
        (Real.sqrt (1 + 3 * s ^ 7) - 1) ^ 2) :=
      (continuous_const.add hu_cont).add (hu_cont.pow 2)
    have hdiv_cont : ContinuousAt (fun s : ℝ =>
        (1 + (Real.sqrt (1 + 3 * s ^ 7) - 1) + (Real.sqrt (1 + 3 * s ^ 7) - 1) ^ 2) /
          (2 + Real.sqrt (1 + 3 * s ^ 7))) 1 :=
      hnum_cont.continuousAt.div (continuous_const.add hsq_cont).continuousAt hden_ne
    have hpoly_cont : Continuous (fun s : ℝ =>
        1 + s + s ^ 2 + s ^ 3 + s ^ 4 + s ^ 5 + s ^ 6) := by fun_prop
    have hsub_cont : Continuous (fun s : ℝ => 7 / 4 * (1 + s + s ^ 2)) := by fun_prop
    exact ((hdiv_cont.mul hpoly_cont.continuousAt).mul continuousAt_const).sub hsub_cont.continuousAt
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hH1 : 0 < H 1 := by
    have h4 : Real.sqrt (1 + 3 * (1 : ℝ) ^ 7) = 2 := by
      rw [show (1 + 3 * (1 : ℝ) ^ 7) = 4 by norm_num, hsqrt4]
    have hval : H 1 = 21 / 4 * (γ ^ 4 - 1) := by
      dsimp only [H]
      rw [h4]
      ring
    have hγ4 : 1 < γ ^ 4 := one_lt_pow₀ hγ_gt1 (by norm_num)
    linarith
  have hev_H : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < H s :=
    hH_cont.tendsto.mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds hH1)
  have hpos_s : ∀ᶠ s in 𝓝[<] (1 : ℝ), (0 : ℝ) < s := nhdsWithin_le_nhds (lt_mem_nhds one_pos)
  have hlt1_s : ∀ᶠ s in 𝓝[<] (1 : ℝ), s < 1 := self_mem_nhdsWithin
  obtain ⟨s, hHs_pos, hs_pos, hs_lt1⟩ := (hev_H.and (hpos_s.and hlt1_s)).exists
  let u : ℝ := Real.sqrt (1 + 3 * s ^ 7) - 1
  have hs7_pos : 0 < s ^ 7 := pow_pos hs_pos 7
  have hs7_lt1 : s ^ 7 < 1 := pow_lt_one₀ (le_of_lt hs_pos) hs_lt1 (by norm_num : 7 ≠ 0)
  have hsq_gt1 : 1 < Real.sqrt (1 + 3 * s ^ 7) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 3 * s ^ 7) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hsq_lt2 : Real.sqrt (1 + 3 * s ^ 7) < 2 := by
    calc
      Real.sqrt (1 + 3 * s ^ 7) < Real.sqrt 4 := Real.sqrt_lt_sqrt (by positivity) (by linarith)
      _ = 2 := hsqrt4
  have hu0 : 0 < u := by dsimp only [u]; linarith
  have hu1 : u < 1 := by dsimp only [u]; linarith
  have hu_eq : 2 * u + u ^ 2 = 3 * s ^ 7 := by
    have hsq2 : Real.sqrt (1 + 3 * s ^ 7) ^ 2 = 1 + 3 * s ^ 7 := Real.sq_sqrt (by positivity)
    dsimp only [u]
    nlinarith
  have hM0 : ∀ t : ℝ, 0 < t →
      7 / 4 * s ^ 3 - 7 / 4 ≤ (2 * u + u ^ 2) / 4 * t ^ 4 + 1 / t ^ 3 + 0 * t ^ 3 - 7 / 4 := by
    intro t ht
    rw [hu_eq, zero_mul, add_zero]
    have hdiff : (3 * s ^ 7 / 4 * t ^ 4 + 1 / t ^ 3) - 7 / 4 * s ^ 3 =
        s ^ 3 / (4 * (s * t) ^ 3) * (3 * (s * t) ^ 7 - 7 * (s * t) ^ 3 + 4) := by
      field_simp
      ring
    have hfac := poly_seven_factor (s * t)
    have hpoly_nn : 0 ≤ 3 * (s * t) ^ 7 - 7 * (s * t) ^ 3 + 4 := by
      rw [hfac]
      have hst : 0 < s * t := mul_pos hs_pos ht
      positivity
    have hnn : 0 ≤ s ^ 3 / (4 * (s * t) ^ 3) * (3 * (s * t) ^ 7 - 7 * (s * t) ^ 3 + 4) := by
      positivity
    linarith
  let L : ℝ := (1 - u ^ 3) / 3 * γ ^ 4 + 7 / 4 * s ^ 3 - 7 / 4
  have hL_pos : 0 < L := by
    have h1u : 1 - u = 3 * (1 - s ^ 7) / (2 + Real.sqrt (1 + 3 * s ^ 7)) := by
      have hsq2 : Real.sqrt (1 + 3 * s ^ 7) ^ 2 = 1 + 3 * s ^ 7 := Real.sq_sqrt (by positivity)
      have hden : 0 < 2 + Real.sqrt (1 + 3 * s ^ 7) := by linarith
      dsimp only [u]
      rw [eq_div_iff (ne_of_gt hden)]
      nlinarith
    have hL_eq : L = (1 - s) * H s := by
      dsimp only [L, H]
      have h1 : 1 - u ^ 3 = (1 - u) * (1 + u + u ^ 2) := by ring
      have h2 : 1 - s ^ 7 = (1 - s) * (1 + s + s ^ 2 + s ^ 3 + s ^ 4 + s ^ 5 + s ^ 6) := by ring
      have h3 : 1 - s ^ 3 = (1 - s) * (1 + s + s ^ 2) := by ring
      rw [h1, h1u, h2]
      have hden : (2 + Real.sqrt (1 + 3 * s ^ 7)) ≠ 0 := by linarith
      field_simp
      ring
    rw [hL_eq]
    exact mul_pos (sub_pos.mpr hs_lt1) hHs_pos
  have h0_eq : pressureDensity isotropicDensity 0 = isotropicDensity := by
    ext F; unfold pressureDensity isotropicDensity; split_ifs <;> simp
  have hL_le : (L : EReal) ≤
      quasiconvexEnvelope (reducedDensity (pressureDensity isotropicDensity 0)) (flatMat γ) := by
    have hq := le_quasiconvexEnvelope_of_convexOn
      (continuous_affine_frobFour ((1 - u ^ 3) / 12) (7 / 4 * s ^ 3 - 7 / 4))
      (convexOn_affine_frobFour ((1 - u ^ 3) / 12) (7 / 4 * s ^ 3 - 7 / 4)
        (by nlinarith [pow_lt_one₀ (le_of_lt hu0) hu1 (by norm_num : 3 ≠ 0)]))
      (isotropic_affine_minorant hu0 hu1 hM0) (flatMat γ)
    have hf4 : ‖flatMat γ‖ ^ 4 = 4 * γ ^ 4 := by
      have hsq := frobenius_norm_sq_flatMat γ
      nlinarith [show ‖flatMat γ‖ ^ 4 = (‖flatMat γ‖ ^ 2) ^ 2 by ring]
    have hval : (1 - u ^ 3) / 12 * ‖flatMat γ‖ ^ 4 + (7 / 4 * s ^ 3 - 7 / 4) = L := by
      rw [hf4]; dsimp only [L]; ring
    rwa [hval] at hq
  have hE1_eq : membraneEnergy isotropicDensity 0 S (flatEmbedding 1) = (0 : EReal) := by
    unfold membraneEnergy membraneEnergyOfGrad
    simp only [h0_eq, gradMatrix_flatEmbedding]
    have hq0 : quasiconvexEnvelope (reducedDensity isotropicDensity) (flatMat 1) = (0 : EReal) := by
      have hlo : (0 : EReal) ≤ quasiconvexEnvelope (reducedDensity isotropicDensity) (flatMat 1) :=
        le_quasiconvexEnvelope_of_convexOn continuous_const (convexOn_const 0 convex_univ)
          (fun η => le_iInf fun a => isotropic_stressFree.1 _) (flatMat 1)
      let a1 : Fin 3 → ℝ := fun i => if i = 2 then 1 else 0
      have hhi : quasiconvexEnvelope (reducedDensity isotropicDensity) (flatMat 1) ≤ (0 : EReal) := by
        refine (quasiconvexEnvelope_le _).trans ((iInf_le _ a1).trans ?_)
        have hmem : withThirdCol (flatMat 1) a1 = (1 : Mat33) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [withThirdCol, flatMat, a1]
        rw [hmem]
        exact le_of_eq (isotropic_stressFree.2 1 |>.mpr (Submonoid.one_mem _))
      exact le_antisymm hhi hlo
    rw [hq0, show (fun _ : ℝ × ℝ => (0 : EReal)) = fun _ => ((0 : ℝ) : EReal) from rfl,
      setIntegralEReal_const_eq 0 hS_fin]
    simp
  have hC1_eq : membraneCellEnergy isotropicDensity 0 S (flatEmbedding 1) = (0 : EReal) := by
    unfold membraneCellEnergy membraneCellEnergyOfGrad
    simp only [h0_eq, gradMatrix_flatEmbedding]
    have hc0 : quasiconvexCellEnvelope (reducedDensity isotropicDensity) (flatMat 1) = (0 : EReal) := by
      have hlo : (0 : EReal) ≤ quasiconvexCellEnvelope (reducedDensity isotropicDensity) (flatMat 1) :=
        (le_quasiconvexEnvelope_of_convexOn continuous_const (convexOn_const 0 convex_univ)
          (fun η => le_iInf fun a => isotropic_stressFree.1 _) (flatMat 1)).trans
          (quasiconvexEnvelope_le_quasiconvexCellEnvelope _ _)
      let a1 : Fin 3 → ℝ := fun i => if i = 2 then 1 else 0
      have hnbot : reducedDensity isotropicDensity (flatMat 1) ≠ ⊥ :=
        ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (le_iInf fun a => isotropic_stressFree.1 _))
      have hhi : quasiconvexCellEnvelope (reducedDensity isotropicDensity) (flatMat 1) ≤ (0 : EReal) := by
        refine (quasiconvexCellEnvelope_le hnbot).trans ((iInf_le _ a1).trans ?_)
        have hmem : withThirdCol (flatMat 1) a1 = (1 : Mat33) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [withThirdCol, flatMat, a1]
        rw [hmem]
        exact le_of_eq (isotropic_stressFree.2 1 |>.mpr (Submonoid.one_mem _))
      exact le_antisymm hhi hlo
    rw [hc0, show (fun _ : ℝ × ℝ => (0 : EReal)) = fun _ => ((0 : ℝ) : EReal) from rfl,
      setIntegralEReal_const_eq 0 hS_fin]
    simp
  have hEγ_ge : ((L * (volume S).toReal : ℝ) : EReal) ≤
      membraneEnergy isotropicDensity 0 S (flatEmbedding γ) := by
    unfold membraneEnergy membraneEnergyOfGrad
    simp only [gradMatrix_flatEmbedding]
    exact le_setIntegralEReal_of_forall_le hS_fin (fun _ _ => hL_le) hSm
  have hCγ_ge : ((L * (volume S).toReal : ℝ) : EReal) ≤
      membraneCellEnergy isotropicDensity 0 S (flatEmbedding γ) := by
    unfold membraneCellEnergy membraneCellEnergyOfGrad
    simp only [gradMatrix_flatEmbedding]
    exact le_setIntegralEReal_of_forall_le hS_fin
      (fun _ _ => hL_le.trans (quasiconvexEnvelope_le_quasiconvexCellEnvelope _ _)) hSm
  have hlt : (0 : EReal) < ((L * (volume S).toReal : ℝ) : EReal) := by
    rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_lt_coe_iff]
    exact mul_pos hL_pos hS_toReal_pos
  have hltE : membraneEnergy isotropicDensity 0 S (flatEmbedding 1) <
      membraneEnergy isotropicDensity 0 S (flatEmbedding γ) := by
    rw [hE1_eq]; exact lt_of_lt_of_le hlt hEγ_ge
  have hltC : membraneCellEnergy isotropicDensity 0 S (flatEmbedding 1) <
      membraneCellEnergy isotropicDensity 0 S (flatEmbedding γ) := by
    rw [hC1_eq]; exact lt_of_lt_of_le hlt hCγ_ge
  exact ⟨γ, hγ_gt1, hminG, hminC, hltE, hltC,
    fun hmin0 => not_lt_of_ge (hmin0 (flatEmbedding 1)) hltE,
    fun hmin0 => not_lt_of_ge (hmin0 (flatEmbedding 1)) hltC⟩

theorem isotropic_minimizers_depend_on_pressure {π : ℝ} (hπ : π ≠ 0)
    {S : Set (ℝ × ℝ)} (hSm : MeasurableSet S) (hS_pos : 0 < volume S) (hS_fin : volume S < ⊤) :
    ∃ y : ℝ × ℝ → Vec3,
      (IsMembraneMinimizer isotropicDensity 0 S y ↔
        ¬ IsMembraneMinimizer isotropicDensity π S y) ∧
      (IsMembraneCellMinimizer isotropicDensity 0 S y ↔
        ¬ IsMembraneCellMinimizer isotropicDensity π S y) := by
  rcases lt_or_gt_of_ne hπ with hneg | hpos
  · obtain ⟨γ, _, hminG, hminC, _, _, hnot0, hnotC0⟩ :=
      isotropic_scaled_minimizes_neg_not_zero hneg hSm hS_pos hS_fin
    refine ⟨flatEmbedding γ, ?_, ?_⟩
    · exact ⟨fun h0 => absurd h0 hnot0, fun hnot => absurd (fun y => hminG (gradMatrix y)) hnot⟩
    · exact ⟨fun h0 => absurd h0 hnotC0, fun hnot => absurd (fun y => hminC (gradMatrix y)) hnot⟩
  · have hmin0 := isotropic_identity_minimizes_zero hSm hS_fin
    obtain ⟨_, _, _, _, _, hnotπ, hnotCπ⟩ :=
      isotropic_identity_not_minimizer_pos hpos hSm hS_pos hS_fin
    refine ⟨flatEmbedding 1, ?_, ?_⟩
    · exact ⟨fun _ => hnotπ, fun _ => hmin0.2.1⟩
    · exact ⟨fun _ => hnotCπ, fun _ => hmin0.2.2.2⟩

theorem exists_physical_counterexample :
    ∃ W : Mat33 → EReal,
      MembraneHypotheses W 4 (1 / 12) (7 / 4) ∧
      Isotropic W ∧
      FrameIndifferent W ∧
      StressFree W ∧
      LinearDetControl W (1 / 8) ∧
      (∀ π : ℝ, π ≠ 0 →
        ¬ KruzikRivaConjectureFor W π ∧ ¬ KruzikRivaCellConjectureFor W π) ∧
      (∀ π : ℝ, π ≠ 0 → ∀ S : Set (ℝ × ℝ),
        MeasurableSet S → 0 < volume S → volume S < ⊤ →
        ∃ y : ℝ × ℝ → Vec3,
          (IsMembraneMinimizer W 0 S y ↔ ¬ IsMembraneMinimizer W π S y) ∧
          (IsMembraneCellMinimizer W 0 S y ↔ ¬ IsMembraneCellMinimizer W π S y)) :=
  ⟨isotropicDensity, isotropic_membraneHypotheses, isotropic_isotropic,
    isotropic_frameIndifferent, isotropic_stressFree, isotropic_linearDetControl,
    fun π hπ => ⟨not_kruzikRivaConjectureFor_isotropicDensity π hπ,
      not_kruzikRivaCellConjectureFor_isotropicDensity π hπ⟩,
    fun _ hπ _ hSm hS_pos hS_fin =>
      isotropic_minimizers_depend_on_pressure hπ hSm hS_pos hS_fin⟩

end MembranePressure
