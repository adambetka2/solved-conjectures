module

public import MembranePressure.ThermodynamicGap
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped Matrix Matrix.Norms.Frobenius
open MeasureTheory Set Filter Topology

namespace MembranePressure

def kruzikRivaDensity (F : Mat33) : EReal :=
  if 0 < F.det then
    (((colNorm (matCol F 0) ^ 3 + colNorm (matCol F 1) ^ 3 + colNorm (matCol F 2) ^ 3) / 3
      + 1 / F.det : ℝ) : EReal)
  else
    ⊤

def kruzikRivaShifted (F : Mat33) : EReal :=
  if 0 < F.det then
    (((colNorm (matCol F 0) ^ 3 + colNorm (matCol F 1) ^ 3 + colNorm (matCol F 2) ^ 3) / 3
      + 1 / F.det - 2 : ℝ) : EReal)
  else
    ⊤

lemma kruzikRivaDensity_eq_separable :
    kruzikRivaDensity =
      separableDensity
        (fun ξ : Mat32 => (colNorm (col0 ξ) ^ 3 + colNorm (col1 ξ) ^ 3) / 3)
        (fun a : Fin 3 → ℝ => colNorm a ^ 3 / 3)
        (fun d : ℝ => 1 / d) := by
  ext F
  unfold kruzikRivaDensity separableDensity
  split_ifs with hdet
  · congr 1
    have h0 : col0 (firstTwoCols F) = matCol F 0 := rfl
    have h1 : col1 (firstTwoCols F) = matCol F 1 := rfl
    dsimp only
    rw [h0, h1]
    ring
  · rfl

lemma sum_sq_cube_le_three_sum_cube_sq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a ^ 2 + b ^ 2 + c ^ 2) ^ 3 ≤ 3 * (a ^ 3 + b ^ 3 + c ^ 3) ^ 2 := by
  by_cases hzero : a ^ 2 + b ^ 2 + c ^ 2 = 0
  · rw [hzero]
    have hnn : 0 ≤ 3 * (a ^ 3 + b ^ 3 + c ^ 3) ^ 2 := by positivity
    linarith
  · have hpos : 0 < a ^ 2 + b ^ 2 + c ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hzero)
    have hcs1 : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ (a ^ 3 + b ^ 3 + c ^ 3) * (a + b + c) := by
      have hdiff : (a ^ 3 + b ^ 3 + c ^ 3) * (a + b + c) - (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 =
          a * b * (a - b) ^ 2 + b * c * (b - c) ^ 2 + c * a * (c - a) ^ 2 := by ring
      have hnn : 0 ≤ a * b * (a - b) ^ 2 + b * c * (b - c) ^ 2 + c * a * (c - a) ^ 2 := by
        positivity
      linarith
    have hcs2 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      have hdiff : 3 * (a ^ 2 + b ^ 2 + c ^ 2) - (a + b + c) ^ 2 =
          (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by ring
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    have h4 : (a ^ 2 + b ^ 2 + c ^ 2) ^ 4 ≤
        3 * (a ^ 3 + b ^ 3 + c ^ 3) ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      have hsq : ((a ^ 2 + b ^ 2 + c ^ 2) ^ 2) ^ 2 ≤ ((a ^ 3 + b ^ 3 + c ^ 3) * (a + b + c)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcs1 2
      have hmul : (a ^ 3 + b ^ 3 + c ^ 3) ^ 2 * (a + b + c) ^ 2 ≤
          (a ^ 3 + b ^ 3 + c ^ 3) ^ 2 * (3 * (a ^ 2 + b ^ 2 + c ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs2 (by positivity)
      linarith [show ((a ^ 2 + b ^ 2 + c ^ 2) ^ 2) ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2) ^ 4 by ring,
        show ((a ^ 3 + b ^ 3 + c ^ 3) * (a + b + c)) ^ 2 =
          (a ^ 3 + b ^ 3 + c ^ 3) ^ 2 * (a + b + c) ^ 2 by ring]
    nlinarith

lemma frob_cube_le_sqrt_three_colCube (F : Mat33) :
    ‖F‖ ^ 3 ≤ Real.sqrt 3 *
      (colNorm (matCol F 0) ^ 3 + colNorm (matCol F 1) ^ 3 + colNorm (matCol F 2) ^ 3) := by
  have h0 := colNorm_nonneg (matCol F 0)
  have h1 := colNorm_nonneg (matCol F 1)
  have h2 := colNorm_nonneg (matCol F 2)
  have hsq : (‖F‖ ^ 3) ^ 2 ≤
      (Real.sqrt 3 * (colNorm (matCol F 0) ^ 3 + colNorm (matCol F 1) ^ 3 +
        colNorm (matCol F 2) ^ 3)) ^ 2 := by
    have hf := frobenius_norm_sq_mat33 F
    have hpow := sum_sq_cube_le_three_sum_cube_sq h0 h1 h2
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc
      (‖F‖ ^ 3) ^ 2 = (‖F‖ ^ 2) ^ 3 := by ring
      _ = (colNorm (matCol F 0) ^ 2 + colNorm (matCol F 1) ^ 2 + colNorm (matCol F 2) ^ 2) ^ 3 := by
        rw [hf]
      _ ≤ 3 * (colNorm (matCol F 0) ^ 3 + colNorm (matCol F 1) ^ 3 + colNorm (matCol F 2) ^ 3) ^ 2 :=
        hpow
      _ = (Real.sqrt 3 * (colNorm (matCol F 0) ^ 3 + colNorm (matCol F 1) ^ 3 +
            colNorm (matCol F 2) ^ 3)) ^ 2 := by
        rw [mul_pow, h3]
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h

lemma continuous_kruzikRivaDensity : Continuous kruzikRivaDensity := by
  rw [continuous_iff_continuousAt]
  intro F₀
  by_cases hpos : 0 < F₀.det
  · have hopen : IsOpen {F : Mat33 | 0 < F.det} := isOpen_lt continuous_const continuous_det_mat33
    have hmem : {F : Mat33 | 0 < F.det} ∈ 𝓝 F₀ := hopen.mem_nhds hpos
    have hcont_f : ContinuousAt
        (fun F : Mat33 =>
          (((colNorm (matCol F 0) ^ 3 + colNorm (matCol F 1) ^ 3 + colNorm (matCol F 2) ^ 3) / 3
            + 1 / F.det : ℝ) : EReal)) F₀ := by
      have hcoe : Continuous (fun r : ℝ => (r : EReal)) := EReal.continuous_coe_iff.mpr continuous_id
      refine hcoe.continuousAt.comp ?_
      have hc0 : Continuous (fun F : Mat33 => colNorm (matCol F 0)) := by
        unfold colNorm matCol; refine Real.continuous_sqrt.comp ?_; fun_prop
      have hc1 : Continuous (fun F : Mat33 => colNorm (matCol F 1)) := by
        unfold colNorm matCol; refine Real.continuous_sqrt.comp ?_; fun_prop
      have hc2 : Continuous (fun F : Mat33 => colNorm (matCol F 2)) := by
        unfold colNorm matCol; refine Real.continuous_sqrt.comp ?_; fun_prop
      have hnum : ContinuousAt
          (fun F : Mat33 =>
            (colNorm (matCol F 0) ^ 3 + colNorm (matCol F 1) ^ 3 + colNorm (matCol F 2) ^ 3) / 3) F₀ :=
        (((hc0.pow 3).add (hc1.pow 3)).add (hc2.pow 3)).div_const 3 |>.continuousAt
      have hinv : ContinuousAt (fun F : Mat33 => 1 / F.det) F₀ :=
        continuousAt_const.div continuous_det_mat33.continuousAt (ne_of_gt hpos)
      exact hnum.add hinv
    refine hcont_f.congr ?_
    filter_upwards [hmem] with F hF
    simp [kruzikRivaDensity, hF]
  · have hle : F₀.det ≤ 0 := not_lt.mp hpos
    have hval : kruzikRivaDensity F₀ = ⊤ := by simp [kruzikRivaDensity, hpos]
    rw [ContinuousAt, hval, EReal.tendsto_nhds_top_iff_real]
    intro M
    let ε : ℝ := 1 / (max M 0 + 1)
    have hε : 0 < ε := by positivity
    have hopen : IsOpen {F : Mat33 | F.det < ε} := isOpen_lt continuous_det_mat33 continuous_const
    have hmem : {F : Mat33 | F.det < ε} ∈ 𝓝 F₀ := hopen.mem_nhds (lt_of_le_of_lt hle hε)
    filter_upwards [hmem] with F hF
    unfold kruzikRivaDensity
    split_ifs with hFd
    · rw [EReal.coe_lt_coe_iff]
      have hinv : max M 0 + 1 < 1 / F.det := by
        rw [lt_div_iff₀ hFd]
        have := (lt_div_iff₀ (show (0 : ℝ) < max M 0 + 1 by positivity)).mp hF
        linarith
      have hnn : 0 ≤ (colNorm (matCol F 0) ^ 3 + colNorm (matCol F 1) ^ 3 +
          colNorm (matCol F 2) ^ 3) / 3 := by
        have := colNorm_nonneg (matCol F 0)
        have := colNorm_nonneg (matCol F 1)
        have := colNorm_nonneg (matCol F 2)
        positivity
      linarith [le_max_left M 0]
    · exact EReal.coe_lt_top M

theorem kruzikRiva_membraneHypotheses :
    MembraneHypotheses kruzikRivaDensity 3 (1 / (3 * Real.sqrt 3)) 1 := by
  refine ⟨by norm_num, by positivity, by norm_num, continuous_kruzikRivaDensity, ?_, ?_, ?_⟩
  · intro F
    unfold kruzikRivaDensity
    split_ifs with hdet
    · exact ⟨fun h => absurd h (EReal.coe_ne_top _), fun h => absurd hdet (not_lt.mpr h)⟩
    · exact ⟨fun _ => not_lt.mp hdet, fun _ => rfl⟩
  · intro F
    unfold kruzikRivaDensity
    split_ifs with hdet
    · rw [EReal.coe_le_coe_iff]
      have hpow : ‖F‖ ^ (3 : ℝ) = ‖F‖ ^ (3 : ℕ) := Real.rpow_natCast ‖F‖ 3
      rw [hpow]
      have h1 := frob_cube_le_sqrt_three_colCube F
      have hs3 : 0 < 3 * Real.sqrt 3 := by positivity
      have h2 : 1 / (3 * Real.sqrt 3) * ‖F‖ ^ 3 ≤
          (colNorm (matCol F 0) ^ 3 + colNorm (matCol F 1) ^ 3 + colNorm (matCol F 2) ^ 3) / 3 := by
        rw [one_div, inv_mul_le_iff₀ hs3]
        linarith
      have h3 : 0 < 1 / F.det := div_pos one_pos hdet
      linarith
    · exact le_top
  · intro δ hδ
    refine ⟨max 1 (1 / δ), by positivity, fun F hF => ?_⟩
    have hdet : 0 < F.det := lt_of_lt_of_le hδ hF
    unfold kruzikRivaDensity
    simp only [hdet, ↓reduceIte, EReal.coe_le_coe_iff]
    have hpow : ‖F‖ ^ (3 : ℝ) = ‖F‖ ^ (3 : ℕ) := Real.rpow_natCast ‖F‖ 3
    rw [hpow]
    have hfsq := frobenius_norm_sq_mat33 F
    have hc_le : ∀ j : Fin 3, colNorm (matCol F j) ≤ ‖F‖ := by
      intro j
      have hsq : colNorm (matCol F j) ^ 2 ≤ ‖F‖ ^ 2 := by
        rw [hfsq]
        fin_cases j
        · change colNorm (matCol F 0) ^ 2 ≤ _
          nlinarith [sq_nonneg (colNorm (matCol F 1)), sq_nonneg (colNorm (matCol F 2))]
        · change colNorm (matCol F 1) ^ 2 ≤ _
          nlinarith [sq_nonneg (colNorm (matCol F 0)), sq_nonneg (colNorm (matCol F 2))]
        · change colNorm (matCol F 2) ^ 2 ≤ _
          nlinarith [sq_nonneg (colNorm (matCol F 0)), sq_nonneg (colNorm (matCol F 1))]
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (colNorm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
    have hc0 : colNorm (matCol F 0) ^ 3 ≤ ‖F‖ ^ 3 :=
      pow_le_pow_left₀ (colNorm_nonneg _) (hc_le 0) 3
    have hc1 : colNorm (matCol F 1) ^ 3 ≤ ‖F‖ ^ 3 :=
      pow_le_pow_left₀ (colNorm_nonneg _) (hc_le 1) 3
    have hc2 : colNorm (matCol F 2) ^ 3 ≤ ‖F‖ ^ 3 :=
      pow_le_pow_left₀ (colNorm_nonneg _) (hc_le 2) 3
    have hinv : 1 / F.det ≤ 1 / δ := one_div_le_one_div_of_le hδ hF
    have hC1 : (1 : ℝ) ≤ max 1 (1 / δ) := le_max_left _ _
    have hC2 : 1 / δ ≤ max 1 (1 / δ) := le_max_right _ _
    have hn3 : 0 ≤ ‖F‖ ^ 3 := by positivity
    nlinarith

theorem kruzikRiva_frameIndifferent : FrameIndifferent kruzikRivaDensity := by
  intro R hR F
  have hdet : (R * F).det = F.det := by
    rw [Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.mp hR).2, one_mul]
  have hcol : ∀ j : Fin 3, colNorm (matCol (R * F) j) = colNorm (matCol F j) := by
    intro j
    have heq : matCol (R * F) j = R.mulVec (matCol F j) := by
      ext i
      simp [matCol, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [heq, colNorm_mulVec_of_mem_so3 hR]
  simp [kruzikRivaDensity, hdet, hcol]

lemma kruzikRiva_lower_bound (π : ℝ) (hπ : -1 < π) (F : Mat33) :
    ((2 * Real.sqrt (1 + π) : ℝ) : EReal) ≤ pressureDensity kruzikRivaDensity π F := by
  unfold pressureDensity kruzikRivaDensity
  split_ifs with hdet
  · rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have h0 := colNorm_nonneg (matCol F 0)
    have h1 := colNorm_nonneg (matCol F 1)
    have h2 := colNorm_nonneg (matCol F 2)
    have hhad : F.det ≤ colNorm (matCol F 0) * colNorm (matCol F 1) * colNorm (matCol F 2) :=
      (le_abs_self _).trans (abs_det_le_mul_colNorms F)
    have ham := am_gm_three_cube _ _ _ h0 h1 h2
    have hinv := am_gm_two_inv (1 + π) F.det (by linarith) hdet
    linarith
  · rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top

theorem kruzikRivaShifted_stressFree : StressFree kruzikRivaShifted := by
  constructor
  · intro F
    unfold kruzikRivaShifted
    split_ifs with hdet
    · rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff]
      have h0 := colNorm_nonneg (matCol F 0)
      have h1 := colNorm_nonneg (matCol F 1)
      have h2 := colNorm_nonneg (matCol F 2)
      have hhad : F.det ≤ colNorm (matCol F 0) * colNorm (matCol F 1) * colNorm (matCol F 2) :=
        (le_abs_self _).trans (abs_det_le_mul_colNorms F)
      have ham := am_gm_three_cube _ _ _ h0 h1 h2
      have hinv := am_gm_two_inv 1 F.det zero_le_one hdet
      rw [Real.sqrt_one] at hinv
      linarith
    · exact le_top
  · intro F
    constructor
    · intro hzero
      unfold kruzikRivaShifted at hzero
      split_ifs at hzero with hdet
      · rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_eq_coe_iff] at hzero
        have h0 := colNorm_nonneg (matCol F 0)
        have h1 := colNorm_nonneg (matCol F 1)
        have h2 := colNorm_nonneg (matCol F 2)
        have hhad : F.det ≤ colNorm (matCol F 0) * colNorm (matCol F 1) * colNorm (matCol F 2) :=
          (le_abs_self _).trans (abs_det_le_mul_colNorms F)
        have ham := am_gm_three_cube _ _ _ h0 h1 h2
        have hinv := am_gm_two_inv 1 F.det zero_le_one hdet
        rw [Real.sqrt_one] at hinv
        have hdet_eq : F.det = 1 := by
          have hsq : (F.det - 1) ^ 2 / F.det = F.det + 1 / F.det - 2 := by
            field_simp
            ring
          have hle0 : F.det + 1 / F.det - 2 ≤ 0 := by linarith
          have hsq_le : (F.det - 1) ^ 2 ≤ 0 := by
            have := mul_nonpos_of_nonpos_of_nonneg (show (F.det - 1) ^ 2 / F.det ≤ 0 by linarith)
              (le_of_lt hdet)
            rwa [div_mul_cancel₀ _ (ne_of_gt hdet)] at this
          have hsq0 : (F.det - 1) ^ 2 = 0 := le_antisymm hsq_le (sq_nonneg _)
          linarith [sq_eq_zero_iff.mp hsq0]
        have hsum_eq : colNorm (matCol F 0) ^ 3 + colNorm (matCol F 1) ^ 3 +
            colNorm (matCol F 2) ^ 3 = 3 := by
          rw [hdet_eq] at hzero
          linarith
        have hprod_ge : 1 ≤ colNorm (matCol F 0) * colNorm (matCol F 1) * colNorm (matCol F 2) := by
          rwa [hdet_eq] at hhad
        have hprod_eq : colNorm (matCol F 0) * colNorm (matCol F 1) * colNorm (matCol F 2) = 1 := by
          linarith
        have hpos_sum : 0 < colNorm (matCol F 0) + colNorm (matCol F 1) + colNorm (matCol F 2) := by
          by_contra hle
          have hle' : colNorm (matCol F 0) + colNorm (matCol F 1) + colNorm (matCol F 2) ≤ 0 :=
            not_lt.mp hle
          have hc0 : colNorm (matCol F 0) = 0 := by linarith
          rw [hc0] at hprod_eq
          norm_num at hprod_eq
        have hdiff_eq : (colNorm (matCol F 0) + colNorm (matCol F 1) + colNorm (matCol F 2)) *
            ((colNorm (matCol F 0) - colNorm (matCol F 1)) ^ 2 +
             (colNorm (matCol F 1) - colNorm (matCol F 2)) ^ 2 +
             (colNorm (matCol F 2) - colNorm (matCol F 0)) ^ 2) = 0 := by
          have halg : (colNorm (matCol F 0) + colNorm (matCol F 1) + colNorm (matCol F 2)) *
              ((colNorm (matCol F 0) - colNorm (matCol F 1)) ^ 2 +
               (colNorm (matCol F 1) - colNorm (matCol F 2)) ^ 2 +
               (colNorm (matCol F 2) - colNorm (matCol F 0)) ^ 2) =
              2 * (colNorm (matCol F 0) ^ 3 + colNorm (matCol F 1) ^ 3 + colNorm (matCol F 2) ^ 3 -
                3 * (colNorm (matCol F 0) * colNorm (matCol F 1) * colNorm (matCol F 2))) := by
            ring
          rw [halg, hsum_eq, hprod_eq]
          ring
        have hsq_zero : (colNorm (matCol F 0) - colNorm (matCol F 1)) ^ 2 +
            (colNorm (matCol F 1) - colNorm (matCol F 2)) ^ 2 +
            (colNorm (matCol F 2) - colNorm (matCol F 0)) ^ 2 = 0 := by
          rcases mul_eq_zero.mp hdiff_eq with h | h
          · linarith
          · exact h
        have h01_sq : (colNorm (matCol F 0) - colNorm (matCol F 1)) ^ 2 = 0 := by
          linarith [sq_nonneg (colNorm (matCol F 0) - colNorm (matCol F 1)),
            sq_nonneg (colNorm (matCol F 1) - colNorm (matCol F 2)),
            sq_nonneg (colNorm (matCol F 2) - colNorm (matCol F 0))]
        have h12_sq : (colNorm (matCol F 1) - colNorm (matCol F 2)) ^ 2 = 0 := by
          linarith [sq_nonneg (colNorm (matCol F 0) - colNorm (matCol F 1)),
            sq_nonneg (colNorm (matCol F 1) - colNorm (matCol F 2)),
            sq_nonneg (colNorm (matCol F 2) - colNorm (matCol F 0))]
        have heq01 : colNorm (matCol F 0) = colNorm (matCol F 1) := by
          linarith [sq_eq_zero_iff.mp h01_sq]
        have heq12 : colNorm (matCol F 1) = colNorm (matCol F 2) := by
          linarith [sq_eq_zero_iff.mp h12_sq]
        have hc0_cube : colNorm (matCol F 0) ^ 3 = 1 := by
          rw [← heq12, ← heq01] at hsum_eq
          linarith
        have hc0_eq : colNorm (matCol F 0) = 1 := by
          have : (colNorm (matCol F 0) - 1) *
              (colNorm (matCol F 0) ^ 2 + colNorm (matCol F 0) + 1) = 0 := by
            linarith
          rcases mul_eq_zero.mp this with h | h
          · linarith
          · nlinarith
        exact mem_so3_of_unit_cols_det_one hdet_eq hc0_eq (heq01.symm.trans hc0_eq)
          (heq12.symm.trans (heq01.symm.trans hc0_eq))
      · exact absurd hzero EReal.top_ne_zero
    · intro hF
      have hdet : F.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hF).2
      have hcol : ∀ j : Fin 3, colNorm (matCol F j) = 1 := by
        intro j
        have horth : Fᵀ * F = 1 := by
          have h := (Matrix.mem_specialOrthogonalGroup_iff.mp hF).1
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp h
        have hdiag := congr_fun (congr_fun horth j) j
        have hsq : colNorm (matCol F j) ^ 2 = 1 := by
          rw [colNorm_sq]
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
            Fin.sum_univ_three, matCol, sq] using hdiag
        have h := congr_arg Real.sqrt hsq
        rwa [Real.sqrt_sq (colNorm_nonneg _), Real.sqrt_one] at h
      unfold kruzikRivaShifted
      rw [hdet]
      simp only [zero_lt_one, ↓reduceIte, hcol]
      norm_num

lemma kruzikRiva_affine_minorant {π u : ℝ} (hu0 : 0 < u) (_hu1 : u < 1)
    (hπu : 0 ≤ π + u ^ 2) (ζ : Mat32) :
    (((1 - u ^ 3) / 3 * (colNorm (col0 ζ) ^ 3 + colNorm (col1 ζ) ^ 3)
      + 2 * Real.sqrt (π + u ^ 2) : ℝ) : EReal) ≤
      reducedDensity (pressureDensity kruzikRivaDensity π) ζ := by
  refine le_iInf fun a => ?_
  unfold pressureDensity kruzikRivaDensity
  split_ifs with hdet
  · rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    set x := colNorm (col0 ζ)
    set y := colNorm (col1 ζ)
    set z := colNorm a
    set d := (withThirdCol ζ a).det
    set s := x ^ 3 + y ^ 3
    have hx : 0 ≤ x := colNorm_nonneg _
    have hy : 0 ≤ y := colNorm_nonneg _
    have hz : 0 ≤ z := colNorm_nonneg _
    have hhad : d ≤ x * y * z := (le_abs_self _).trans (abs_det_withThirdCol_le ζ a)
    have hs_pos : 0 < s := by
      by_contra hle
      have hs0 : s ≤ 0 := not_lt.mp hle
      dsimp only [s] at hs0
      have hx3 : x ^ 3 = 0 := by linarith [pow_nonneg hx 3, pow_nonneg hy 3]
      have hx0 : x = 0 := by
        by_contra hne
        have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
        linarith [pow_pos hxp 3]
      rw [hx0] at hhad
      linarith
    have hd_cube : 4 * d ^ 3 ≤ s ^ 2 * z ^ 3 := by
      have h1 : d ^ 3 ≤ (x * y * z) ^ 3 := pow_le_pow_left₀ (le_of_lt hdet) hhad 3
      have h2 : 4 * x ^ 3 * y ^ 3 ≤ s ^ 2 := by
        have : s ^ 2 - 4 * x ^ 3 * y ^ 3 = (x ^ 3 - y ^ 3) ^ 2 := by ring
        nlinarith [sq_nonneg (x ^ 3 - y ^ 3)]
      have h3 : 4 * (x * y * z) ^ 3 = (4 * x ^ 3 * y ^ 3) * z ^ 3 := by ring
      have h4 : (4 * x ^ 3 * y ^ 3) * z ^ 3 ≤ s ^ 2 * z ^ 3 :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg hz 3)
      linarith
    have hz_lo : 4 * d ^ 3 / (3 * s ^ 2) ≤ z ^ 3 / 3 := by
      have hs2 : 0 < 3 * s ^ 2 := by positivity
      rw [div_le_div_iff₀ hs2 (by norm_num : (0 : ℝ) < 3)]
      linarith
    have hpoly : (1 - u ^ 3) / 3 * s + u ^ 2 * d ≤ s / 3 + 4 * d ^ 3 / (3 * s ^ 2) := by
      have hdiff : s / 3 + 4 * d ^ 3 / (3 * s ^ 2) - ((1 - u ^ 3) / 3 * s + u ^ 2 * d) =
          (u * s - 2 * d) ^ 2 * (u * s + d) / (3 * s ^ 2) := by
        field_simp
        ring
      have hnn : 0 ≤ (u * s - 2 * d) ^ 2 * (u * s + d) / (3 * s ^ 2) := by positivity
      linarith
    have hinv : 2 * Real.sqrt (π + u ^ 2) ≤ (π + u ^ 2) * d + 1 / d :=
      am_gm_two_inv (π + u ^ 2) d hπu hdet
    have hm0 : matCol (withThirdCol ζ a) 0 = col0 ζ := rfl
    have hm1 : matCol (withThirdCol ζ a) 1 = col1 ζ := rfl
    have hm2 : matCol (withThirdCol ζ a) 2 = a := rfl
    rw [hm0, hm1, hm2]
    linarith
  · rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top

lemma kruzikRiva_at_scaled_eq (π : ℝ) (hπ : -1 < π) :
    let γ : ℝ := (1 + π) ^ (-(1 : ℝ) / 6)
    quasiconvexEnvelope (reducedDensity (pressureDensity kruzikRivaDensity π)) (flatMat γ) =
      ((2 * Real.sqrt (1 + π) : ℝ) : EReal) ∧
    quasiconvexCellEnvelope (reducedDensity (pressureDensity kruzikRivaDensity π)) (flatMat γ) =
      ((2 * Real.sqrt (1 + π) : ℝ) : EReal) := by
  intro γ
  have h1π : 0 < 1 + π := by linarith
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos h1π _
  have hγ3 : γ ^ 3 = 1 / Real.sqrt (1 + π) := by
    have h1 : γ ^ 3 = (1 + π) ^ (-(1 : ℝ) / 2) := by
      rw [show γ ^ 3 = γ ^ (3 : ℝ) from (Real.rpow_natCast γ 3).symm,
        ← Real.rpow_mul (le_of_lt h1π)]
      norm_num
    rw [h1, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (le_of_lt h1π)]
    norm_num
  have hlo : ∀ ζ : Mat32, ((2 * Real.sqrt (1 + π) : ℝ) : EReal) ≤
      reducedDensity (pressureDensity kruzikRivaDensity π) ζ :=
    fun ζ => le_iInf fun a => kruzikRiva_lower_bound π hπ (withThirdCol ζ a)
  have hq_lo : ((2 * Real.sqrt (1 + π) : ℝ) : EReal) ≤
      quasiconvexEnvelope (reducedDensity (pressureDensity kruzikRivaDensity π)) (flatMat γ) :=
    le_quasiconvexEnvelope_of_convexOn continuous_const
      (convexOn_const (2 * Real.sqrt (1 + π)) convex_univ) hlo (flatMat γ)
  let a : Fin 3 → ℝ := fun i => if i = 2 then γ else 0
  have hdet : (withThirdCol (flatMat γ) a).det = γ ^ 3 := by
    have h1 := det_withThirdCol_flatMat γ γ
    have h2 : γ ^ 2 * γ = γ ^ 3 := by ring
    simpa [a, h2] using h1
  have hhi_red : reducedDensity (pressureDensity kruzikRivaDensity π) (flatMat γ) ≤
      ((2 * Real.sqrt (1 + π) : ℝ) : EReal) := by
    refine (iInf_le _ a).trans ?_
    unfold pressureDensity kruzikRivaDensity
    simp only [show 0 < (withThirdCol (flatMat γ) a).det by rw [hdet]; exact pow_pos hγ_pos 3,
      ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hm0 : colNorm (matCol (withThirdCol (flatMat γ) a) 0) = γ := by
      have h0 : matCol (withThirdCol (flatMat γ) a) 0 = col0 (flatMat γ) := rfl
      rw [h0, colNorm_col0_flatMat, abs_of_pos hγ_pos]
    have hm1 : colNorm (matCol (withThirdCol (flatMat γ) a) 1) = γ := by
      have h1 : matCol (withThirdCol (flatMat γ) a) 1 = col1 (flatMat γ) := rfl
      rw [h1, colNorm_col1_flatMat, abs_of_pos hγ_pos]
    have hm2 : colNorm (matCol (withThirdCol (flatMat γ) a) 2) = γ := by
      have h2 : matCol (withThirdCol (flatMat γ) a) 2 = a := rfl
      rw [h2]
      simpa [a, abs_of_pos hγ_pos] using colNorm_e3_smul γ
    rw [hm0, hm1, hm2, hdet, hγ3]
    have hs_pos : 0 < Real.sqrt (1 + π) := Real.sqrt_pos.mpr h1π
    have hs_sq : Real.sqrt (1 + π) ^ 2 = 1 + π := Real.sq_sqrt (le_of_lt h1π)
    field_simp
    nlinarith
  have hnbot : reducedDensity (pressureDensity kruzikRivaDensity π) (flatMat γ) ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (hlo (flatMat γ)))
  have hmid := quasiconvexEnvelope_le_quasiconvexCellEnvelope
    (reducedDensity (pressureDensity kruzikRivaDensity π)) (flatMat γ)
  have hcell_hi := (quasiconvexCellEnvelope_le hnbot).trans hhi_red
  exact ⟨le_antisymm (hmid.trans hcell_hi) hq_lo, le_antisymm hcell_hi (hq_lo.trans hmid)⟩

theorem kruzikRiva_formal_formula_false (π : ℝ) (hπ : 0 ≤ π) :
    ((2 * Real.sqrt π : ℝ) : EReal) <
      quasiconvexEnvelope (reducedDensity (pressureDensity kruzikRivaDensity π)) 0 := by
  have h1 : 2 * Real.sqrt π < 2 * Real.sqrt (1 + π) := by
    have hlt : Real.sqrt π < Real.sqrt (1 + π) :=
      Real.sqrt_lt_sqrt hπ (by linarith)
    linarith
  have h2 : ((2 * Real.sqrt (1 + π) : ℝ) : EReal) ≤
      quasiconvexEnvelope (reducedDensity (pressureDensity kruzikRivaDensity π)) 0 :=
    le_quasiconvexEnvelope_of_convexOn continuous_const
      (convexOn_const _ convex_univ)
      (fun ζ => le_iInf fun a => kruzikRiva_lower_bound π (by linarith) _) 0
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr h1) h2

theorem not_kruzikRiva_conjecture_pos (π : ℝ) (hπ : 0 < π) :
    ¬ KruzikRivaConjectureFor kruzikRivaDensity π ∧
    ¬ KruzikRivaCellConjectureFor kruzikRivaDensity π := by
  rw [kruzikRivaDensity_eq_separable]
  have hA_cont : Continuous (fun ξ : Mat32 => (colNorm (col0 ξ) ^ 3 + colNorm (col1 ξ) ^ 3) / 3) := by
    have h := continuous_affine_colCube (1 / 3) 0
    have heq : (fun ξ : Mat32 => (colNorm (col0 ξ) ^ 3 + colNorm (col1 ξ) ^ 3) / 3) =
        fun ξ : Mat32 => 1 / 3 * (colNorm (col0 ξ) ^ 3 + colNorm (col1 ξ) ^ 3) + 0 := by
      ext ξ; ring
    rwa [heq]
  have hA_conv : ConvexOn ℝ Set.univ
      (fun ξ : Mat32 => (colNorm (col0 ξ) ^ 3 + colNorm (col1 ξ) ^ 3) / 3) := by
    have h := convexOn_affine_colCube (1 / 3) 0 (by norm_num)
    have heq : (fun ξ : Mat32 => (colNorm (col0 ξ) ^ 3 + colNorm (col1 ξ) ^ 3) / 3) =
        fun ξ : Mat32 => 1 / 3 * (colNorm (col0 ξ) ^ 3 + colNorm (col1 ξ) ^ 3) + 0 := by
      ext ξ; ring
    rwa [heq]
  have hB_nn : ∀ a : Fin 3 → ℝ, 0 ≤ colNorm a ^ 3 / 3 := fun a =>
    div_nonneg (pow_nonneg (colNorm_nonneg a) 3) (by norm_num)
  have hB_zero : colNorm (0 : Fin 3 → ℝ) ^ 3 / 3 = 0 := by simp [colNorm]
  have hB_cont0 : ContinuousAt (fun a : Fin 3 → ℝ => colNorm a ^ 3 / 3) 0 := by
    have hc : Continuous (fun a : Fin 3 → ℝ => colNorm a) := by
      unfold colNorm; refine Real.continuous_sqrt.comp ?_; fun_prop
    exact ((hc.pow 3).div_const 3).continuousAt
  have he_lo : ∀ F : Mat33, 0 < F.det →
      F.det ≤ (colNorm (col0 (firstTwoCols F)) ^ 3 + colNorm (col1 (firstTwoCols F)) ^ 3) / 3 +
        colNorm (matCol F 2) ^ 3 / 3 := by
    intro F _
    have h0 := colNorm_nonneg (matCol F 0)
    have h1 := colNorm_nonneg (matCol F 1)
    have h2 := colNorm_nonneg (matCol F 2)
    have hhad : F.det ≤ colNorm (matCol F 0) * colNorm (matCol F 1) * colNorm (matCol F 2) :=
      (le_abs_self _).trans (abs_det_le_mul_colNorms F)
    have ham := am_gm_three_cube _ _ _ h0 h1 h2
    have hc0 : col0 (firstTwoCols F) = matCol F 0 := rfl
    have hc1 : col1 (firstTwoCols F) = matCol F 1 := rfl
    rw [hc0, hc1]
    linarith
  have he_attain : ∀ d : ℝ, 0 < d → ∃ F : Mat33, F.det = d ∧
      (colNorm (col0 (firstTwoCols F)) ^ 3 + colNorm (col1 (firstTwoCols F)) ^ 3) / 3 +
        colNorm (matCol F 2) ^ 3 / 3 = d := by
    intro d hd
    let r : ℝ := d ^ ((1 : ℝ) / 3)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hd _
    have hr3 : r ^ 3 = d := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hd)]
      norm_num
    let a : Fin 3 → ℝ := fun i => if i = 2 then r else 0
    refine ⟨withThirdCol (flatMat r) a, ?_, ?_⟩
    · have h1 := det_withThirdCol_flatMat r r
      have h2 : r ^ 2 * r = d := by linarith [show r ^ 2 * r = r ^ 3 by ring]
      simpa [a, h2] using h1
    · rw [firstTwoCols_withThirdCol, matCol_two_withThirdCol, colNorm_col0_flatMat,
        colNorm_col1_flatMat, colNorm_e3_smul, abs_of_pos hr_pos, hr3]
      ring
  have he_mono : StrictMonoOn (fun d : ℝ => d) (Ioi (0 : ℝ)) := fun _ _ _ _ h => h
  have hd0_min : ∀ d : ℝ, 0 < d → (1 : ℝ) + 1 / 1 ≤ d + 1 / d := by
    intro d hd
    have h := am_gm_two_inv 1 d zero_le_one hd
    rw [Real.sqrt_one] at h
    linarith
  let dv : ℝ := 1 / Real.sqrt π
  have hdv_pos : 0 < dv := div_pos one_pos (Real.sqrt_pos.mpr hπ)
  have hdv_min : ∀ d : ℝ, 0 < d → 1 / dv + π * dv ≤ 1 / d + π * d := by
    intro d hd
    have h := am_gm_two_inv π d (le_of_lt hπ) hd
    have hs_sq : Real.sqrt π ^ 2 = π := Real.sq_sqrt (le_of_lt hπ)
    have hdv_val : 1 / dv + π * dv = 2 * Real.sqrt π := by
      have hs_ne : Real.sqrt π ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hπ)
      dsimp only [dv]
      field_simp
      nlinarith
    linarith
  have hΦ_bdd : BddBelow ((fun d : ℝ => 1 / d) '' Ioi (0 : ℝ)) :=
    ⟨0, by rintro _ ⟨d, hd, rfl⟩; have hd' : 0 < d := hd; positivity⟩
  have hΦ_diff : DifferentiableAt ℝ (fun d : ℝ => 1 / d) dv :=
    (differentiableAt_const (1 : ℝ)).div differentiableAt_id (ne_of_gt hdv_pos)
  have hbulk_bdd : BddBelow ((fun d : ℝ => d + 1 / d + π * d) '' Ioi (0 : ℝ)) :=
    ⟨0, by rintro _ ⟨d, hd, rfl⟩; have hd' : 0 < d := hd; positivity⟩
  exact not_const_shift_of_separable_pos hπ hA_cont hA_conv hB_nn hB_zero hB_cont0
    he_lo he_attain he_mono one_pos hd0_min hdv_pos hdv_min hΦ_bdd hΦ_diff hbulk_bdd

lemma kruzikRiva_neg_pressure_divergence {π : ℝ} (hπ_lo : -1 < π) (hπ_neg : π < 0) (M : ℝ) :
    ∃ (ξ : Mat32) (hi lo : ℝ),
      quasiconvexCellEnvelope (reducedDensity (pressureDensity kruzikRivaDensity π)) ξ ≤
        (hi : EReal) ∧
      (lo : EReal) ≤ quasiconvexEnvelope (reducedDensity kruzikRivaDensity) ξ ∧
      hi - lo < M := by
  let p : ℝ := -π
  have hp_pos : 0 < p := neg_pos.mpr hπ_neg
  have hsp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hcoeff_pos : 0 < 2 / 3 * (p * Real.sqrt p) := by positivity
  let lam : ℝ := max 1 ((|M| + 1 / Real.sqrt p + 1) / (2 / 3 * (p * Real.sqrt p)))
  have hlam_ge1 : 1 ≤ lam := le_max_left _ _
  have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos hlam_ge1
  let ξ : Mat32 := flatMat lam
  let t : ℝ := Real.sqrt p * lam
  have ht_pos : 0 < t := mul_pos hsp_pos hlam_pos
  let a : Fin 3 → ℝ := fun i => if i = 2 then t else 0
  have hdet : (withThirdCol ξ a).det = lam ^ 2 * t := by
    simpa [ξ, a] using det_withThirdCol_flatMat lam t
  have hdet_pos : 0 < (withThirdCol ξ a).det := by rw [hdet]; positivity
  let hi : ℝ := (2 * lam ^ 3 + t ^ 3) / 3 + 1 / (lam ^ 2 * t) + π * (lam ^ 2 * t)
  let lo : ℝ := 2 / 3 * lam ^ 3
  refine ⟨ξ, hi, lo, ?_, ?_, ?_⟩
  · have hnbot : reducedDensity (pressureDensity kruzikRivaDensity π) ξ ≠ ⊥ := by
      have hlo_all : ((2 * Real.sqrt (1 + π) : ℝ) : EReal) ≤
          reducedDensity (pressureDensity kruzikRivaDensity π) ξ :=
        le_iInf fun b => kruzikRiva_lower_bound π hπ_lo _
      exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hlo_all)
    calc
      quasiconvexCellEnvelope (reducedDensity (pressureDensity kruzikRivaDensity π)) ξ
          ≤ reducedDensity (pressureDensity kruzikRivaDensity π) ξ :=
        quasiconvexCellEnvelope_le hnbot
      _ ≤ pressureDensity kruzikRivaDensity π (withThirdCol ξ a) := iInf_le _ a
      _ = (hi : EReal) := by
        unfold pressureDensity kruzikRivaDensity
        simp only [hdet_pos, ↓reduceIte, ← EReal.coe_add]
        congr 1
        have hm0 : colNorm (matCol (withThirdCol ξ a) 0) = lam := by
          have h0 : matCol (withThirdCol ξ a) 0 = col0 ξ := rfl
          rw [h0, colNorm_col0_flatMat, abs_of_pos hlam_pos]
        have hm1 : colNorm (matCol (withThirdCol ξ a) 1) = lam := by
          have h1 : matCol (withThirdCol ξ a) 1 = col1 ξ := rfl
          rw [h1, colNorm_col1_flatMat, abs_of_pos hlam_pos]
        have hm2 : colNorm (matCol (withThirdCol ξ a) 2) = t := by
          have h2 : matCol (withThirdCol ξ a) 2 = a := rfl
          rw [h2]
          simpa [a, abs_of_pos ht_pos] using colNorm_e3_smul t
        rw [hm0, hm1, hm2, hdet]
        dsimp only [hi]
        ring
  · have hminor : ∀ ζ : Mat32,
        ((1 / 3 * (colNorm (col0 ζ) ^ 3 + colNorm (col1 ζ) ^ 3) + 0 : ℝ) : EReal) ≤
          reducedDensity kruzikRivaDensity ζ := by
      intro ζ
      refine le_iInf fun b => ?_
      unfold kruzikRivaDensity
      split_ifs with hdb
      · rw [EReal.coe_le_coe_iff]
        have hm0 : matCol (withThirdCol ζ b) 0 = col0 ζ := rfl
        have hm1 : matCol (withThirdCol ζ b) 1 = col1 ζ := rfl
        have hnn : 0 ≤ colNorm (matCol (withThirdCol ζ b) 2) ^ 3 / 3 := by
          have := colNorm_nonneg (matCol (withThirdCol ζ b) 2); positivity
        have hinv : 0 < 1 / (withThirdCol ζ b).det := div_pos one_pos hdb
        rw [hm0, hm1]
        linarith
      · exact le_top
    have hq := le_quasiconvexEnvelope_of_convexOn
      (continuous_affine_colCube (1 / 3) 0)
      (convexOn_affine_colCube (1 / 3) 0 (by norm_num)) hminor ξ
    have hval : 1 / 3 * (colNorm (col0 ξ) ^ 3 + colNorm (col1 ξ) ^ 3) + 0 = lo := by
      simp only [ξ, colNorm_col0_flatMat, colNorm_col1_flatMat, abs_of_pos hlam_pos, lo]
      ring
    rwa [hval] at hq
  · have hsp2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt (le_of_lt hp_pos)
    have hdiff : hi - lo = - (2 / 3 * (p * Real.sqrt p)) * lam ^ 3 + 1 / (Real.sqrt p * lam ^ 3) := by
      dsimp only [hi, lo, t]
      have h1 : (Real.sqrt p * lam) ^ 3 = (p * Real.sqrt p) * lam ^ 3 := by
        calc
          (Real.sqrt p * lam) ^ 3 = Real.sqrt p ^ 2 * Real.sqrt p * lam ^ 3 := by ring
          _ = p * Real.sqrt p * lam ^ 3 := by rw [hsp2]
      have h2 : π = -p := by dsimp only [p]; ring
      rw [h1, h2]
      have h3 : lam ^ 2 * (Real.sqrt p * lam) = Real.sqrt p * lam ^ 3 := by ring
      rw [h3]
      ring
    have hlam3_ge : lam ≤ lam ^ 3 := by nlinarith
    have hinv_le : 1 / (Real.sqrt p * lam ^ 3) ≤ 1 / Real.sqrt p := by
      have h1 : Real.sqrt p ≤ Real.sqrt p * lam ^ 3 := by nlinarith
      exact one_div_le_one_div_of_le hsp_pos h1
    have hlam_bound : (|M| + 1 / Real.sqrt p + 1) / (2 / 3 * (p * Real.sqrt p)) ≤ lam :=
      le_max_right _ _
    have hterm : |M| + 1 / Real.sqrt p + 1 ≤ (2 / 3 * (p * Real.sqrt p)) * lam ^ 3 := by
      have h1 : |M| + 1 / Real.sqrt p + 1 ≤ (2 / 3 * (p * Real.sqrt p)) * lam := by
        rwa [div_le_iff₀ hcoeff_pos, mul_comm] at hlam_bound
      nlinarith
    have hM_le : -|M| ≤ M := neg_abs_le M
    linarith

theorem not_kruzikRiva_conjecture_neg (π : ℝ) (hπ_lo : -1 < π) (hπ_neg : π < 0) :
    ¬ KruzikRivaConjectureFor kruzikRivaDensity π ∧
    ¬ KruzikRivaCellConjectureFor kruzikRivaDensity π := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨ξ, hi, lo, hhi, hlo, hlt⟩ := kruzikRiva_neg_pressure_divergence hπ_lo hπ_neg c
    have h1 : (lo : EReal) + (c : EReal) ≤ (hi : EReal) := by
      calc
        (lo : EReal) + (c : EReal)
            ≤ quasiconvexEnvelope (reducedDensity kruzikRivaDensity) ξ + (c : EReal) :=
          add_le_add hlo le_rfl
        _ = quasiconvexEnvelope (reducedDensity (pressureDensity kruzikRivaDensity π)) ξ :=
          (hc ξ).symm
        _ ≤ quasiconvexCellEnvelope (reducedDensity (pressureDensity kruzikRivaDensity π)) ξ :=
          quasiconvexEnvelope_le_quasiconvexCellEnvelope _ _
        _ ≤ (hi : EReal) := hhi
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    linarith
  · rintro ⟨c, hc⟩
    obtain ⟨ξ, hi, lo, hhi, hlo, hlt⟩ := kruzikRiva_neg_pressure_divergence hπ_lo hπ_neg c
    have h1 : (lo : EReal) + (c : EReal) ≤ (hi : EReal) := by
      calc
        (lo : EReal) + (c : EReal)
            ≤ quasiconvexEnvelope (reducedDensity kruzikRivaDensity) ξ + (c : EReal) :=
          add_le_add hlo le_rfl
        _ ≤ quasiconvexCellEnvelope (reducedDensity kruzikRivaDensity) ξ + (c : EReal) :=
          add_le_add (quasiconvexEnvelope_le_quasiconvexCellEnvelope _ _) le_rfl
        _ = quasiconvexCellEnvelope (reducedDensity (pressureDensity kruzikRivaDensity π)) ξ :=
          (hc ξ).symm
        _ ≤ (hi : EReal) := hhi
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    linarith

theorem not_kruzikRivaConjectureFor_kruzikRivaDensity (π : ℝ) (hπ_lo : -1 < π) (hπ_ne : π ≠ 0) :
    ¬ KruzikRivaConjectureFor kruzikRivaDensity π := by
  rcases lt_or_gt_of_ne hπ_ne with hneg | hpos
  · exact (not_kruzikRiva_conjecture_neg π hπ_lo hneg).1
  · exact (not_kruzikRiva_conjecture_pos π hpos).1

theorem not_kruzikRivaCellConjectureFor_kruzikRivaDensity (π : ℝ) (hπ_lo : -1 < π) (hπ_ne : π ≠ 0) :
    ¬ KruzikRivaCellConjectureFor kruzikRivaDensity π := by
  rcases lt_or_gt_of_ne hπ_ne with hneg | hpos
  · exact (not_kruzikRiva_conjecture_neg π hπ_lo hneg).2
  · exact (not_kruzikRiva_conjecture_pos π hpos).2

theorem not_kruzikRivaConjecture : ¬ KruzikRivaConjecture := by
  intro hconj
  have hpos : (0 : ℝ) < 1 / (3 * Real.sqrt 3) := by positivity
  have h1 := hconj kruzikRivaDensity 3 (1 / (3 * Real.sqrt 3)) 1 1
    kruzikRiva_membraneHypotheses le_rfl (fun _ => by linarith)
  exact not_kruzikRivaConjectureFor_kruzikRivaDensity 1 (by norm_num) one_ne_zero h1

theorem not_kruzikRivaCellConjecture : ¬ KruzikRivaCellConjecture := by
  intro hconj
  have hpos : (0 : ℝ) < 1 / (3 * Real.sqrt 3) := by positivity
  have h1 := hconj kruzikRivaDensity 3 (1 / (3 * Real.sqrt 3)) 1 1
    kruzikRiva_membraneHypotheses le_rfl (fun _ => by linarith)
  exact not_kruzikRivaCellConjectureFor_kruzikRivaDensity 1 (by norm_num) one_ne_zero h1

lemma kruzikRiva_strict_gap_at_identity_pos {π : ℝ} (hπ : 0 < π) :
    ∃ L : ℝ, 2 * Real.sqrt (1 + π) < L ∧
      (L : EReal) ≤
        quasiconvexEnvelope (reducedDensity (pressureDensity kruzikRivaDensity π)) (flatMat 1) := by
  set ε : ℝ := Real.sqrt (1 + π) - 1
  have hε : 0 < ε := by
    have : (1 : ℝ) < Real.sqrt (1 + π) := by
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + π) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
    linarith
  set δ : ℝ := min (1 / 2) (ε / 3)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / 3 := min_le_right _ _
  set u : ℝ := 1 - δ
  have hu0 : 0 < u := by linarith
  have hu1 : u < 1 := by linarith
  have hπu : 0 ≤ π + u ^ 2 := by positivity
  let L : ℝ := (1 - u ^ 3) / 3 * 2 + 2 * Real.sqrt (π + u ^ 2)
  refine ⟨L, ?_, ?_⟩
  · have hsum_gt : Real.sqrt (1 + π) + Real.sqrt (π + u ^ 2) > 2 + ε - δ := by
      have hsu : u < Real.sqrt (π + u ^ 2) := by
        calc
          u = Real.sqrt (u ^ 2) := (Real.sqrt_sq (le_of_lt hu0)).symm
          _ < Real.sqrt (π + u ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
      linarith
    have hpoly_ineq : 3 * (1 + u) ≤ (2 + 3 / 2 * δ) * (1 + u + u ^ 2) := by
      have h1 : (2 + 3 / 2 * δ) * (1 + u + u ^ 2) - 3 * (1 + u) =
          (1 - u) * (3 * u ^ 2 - u + 1) / 2 := by
        dsimp only [u, δ]
        ring
      have h2 : 0 ≤ 3 * u ^ 2 - u + 1 := by nlinarith [sq_nonneg (u - 1 / 6)]
      have h1u : 0 < 1 - u := by linarith
      have h3 : 0 ≤ (1 - u) * (3 * u ^ 2 - u + 1) / 2 := by positivity
      linarith
    have hprod_gt : 3 * (1 + u) < (Real.sqrt (1 + π) + Real.sqrt (π + u ^ 2)) * (1 + u + u ^ 2) := by
      have hpos_q : 0 < 1 + u + u ^ 2 := by positivity
      have hcoef : 2 + 3 / 2 * δ < 2 + ε - δ := by linarith
      nlinarith
    have hmul_gt : (1 - u ^ 2) <
        ((1 - u ^ 3) / 3) * (Real.sqrt (1 + π) + Real.sqrt (π + u ^ 2)) := by
      have h1 : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
      have h2 : 1 - u ^ 3 = (1 - u) * (1 + u + u ^ 2) := by ring
      rw [h1, h2]
      have h1u : 0 < 1 - u := by linarith
      nlinarith
    have hsq_diff : (Real.sqrt (1 + π) - Real.sqrt (π + u ^ 2)) *
        (Real.sqrt (1 + π) + Real.sqrt (π + u ^ 2)) = 1 - u ^ 2 := by
      have h1 : Real.sqrt (1 + π) ^ 2 = 1 + π := Real.sq_sqrt (by linarith)
      have h2 : Real.sqrt (π + u ^ 2) ^ 2 = π + u ^ 2 := Real.sq_sqrt hπu
      nlinarith
    have hpos_s : 0 < Real.sqrt (1 + π) + Real.sqrt (π + u ^ 2) := by
      have : 0 < Real.sqrt (1 + π) := Real.sqrt_pos.mpr (by linarith)
      have : 0 ≤ Real.sqrt (π + u ^ 2) := Real.sqrt_nonneg _
      linarith
    have hlt_sub : Real.sqrt (1 + π) - Real.sqrt (π + u ^ 2) < (1 - u ^ 3) / 3 := by
      nlinarith
    dsimp only [L]
    linarith
  · have hq := le_quasiconvexEnvelope_of_convexOn
      (continuous_affine_colCube ((1 - u ^ 3) / 3) (2 * Real.sqrt (π + u ^ 2)))
      (convexOn_affine_colCube ((1 - u ^ 3) / 3) (2 * Real.sqrt (π + u ^ 2))
        (by nlinarith [pow_lt_one₀ (le_of_lt hu0) hu1 (by norm_num : 3 ≠ 0)]))
      (kruzikRiva_affine_minorant hu0 hu1 hπu) (flatMat 1)
    have hval : (1 - u ^ 3) / 3 * (colNorm (col0 (flatMat 1)) ^ 3 + colNorm (col1 (flatMat 1)) ^ 3)
        + 2 * Real.sqrt (π + u ^ 2) = L := by
      simp only [colNorm_col0_flatMat, colNorm_col1_flatMat, abs_one, one_pow, L]
      ring
    rwa [hval] at hq

lemma kruzikRiva_strict_gap_at_scaled_zero {π : ℝ} (hπ_lo : -1 < π) (hπ_neg : π < 0) :
    let γ : ℝ := (1 + π) ^ (-(1 : ℝ) / 6)
    ∃ L : ℝ, 2 < L ∧
      (L : EReal) ≤ quasiconvexEnvelope (reducedDensity kruzikRivaDensity) (flatMat γ) := by
  intro γ
  have h1π : 0 < 1 + π := by linarith
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos h1π _
  have hγ3 : γ ^ 3 = 1 / Real.sqrt (1 + π) := by
    have h1 : γ ^ 3 = (1 + π) ^ (-(1 : ℝ) / 2) := by
      rw [show γ ^ 3 = γ ^ (3 : ℝ) from (Real.rpow_natCast γ 3).symm,
        ← Real.rpow_mul (le_of_lt h1π)]
      norm_num
    rw [h1, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (le_of_lt h1π)]
    norm_num
  have hs_lt : Real.sqrt (1 + π) < 1 := by
    calc
      Real.sqrt (1 + π) < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt h1π) (by linarith)
      _ = 1 := Real.sqrt_one
  have hγ3_gt : 1 < γ ^ 3 := by
    rw [hγ3, one_lt_div (Real.sqrt_pos.mpr h1π)]
    exact hs_lt
  set u : ℝ := (1 + Real.sqrt (Real.sqrt (1 + π))) / 2
  have hss_pos : 0 < Real.sqrt (Real.sqrt (1 + π)) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr h1π)
  have hss_lt : Real.sqrt (Real.sqrt (1 + π)) < 1 := by
    calc
      Real.sqrt (Real.sqrt (1 + π)) < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) hs_lt
      _ = 1 := Real.sqrt_one
  have hu0 : 0 < u := by dsimp only [u]; linarith
  have hu1 : u < 1 := by dsimp only [u]; linarith
  let L : ℝ := (1 - u ^ 3) / 3 * (2 * γ ^ 3) + 2 * u
  refine ⟨L, ?_, ?_⟩
  · have hu_gt : Real.sqrt (Real.sqrt (1 + π)) < u := by dsimp only [u]; linarith
    have hu2_gt : Real.sqrt (1 + π) < u ^ 2 := by
      have h1 := pow_lt_pow_left₀ hu_gt (le_of_lt hss_pos) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (Real.sqrt_nonneg _)] at h1
    have hu2_γ3 : 1 < u ^ 2 * γ ^ 3 := by
      rw [hγ3, mul_one_div, one_lt_div (Real.sqrt_pos.mpr h1π)]
      exact hu2_gt
    have h1u : 0 < 1 - u := by linarith
    have hquad : 3 * u ^ 2 < 1 + u + u ^ 2 := by nlinarith
    have hdiff : L - 2 = 2 * (1 - u) * ((1 + u + u ^ 2) / 3 * γ ^ 3 - 1) := by
      dsimp only [L]
      ring
    nlinarith
  · have hminor : ∀ ζ : Mat32,
        (((1 - u ^ 3) / 3 * (colNorm (col0 ζ) ^ 3 + colNorm (col1 ζ) ^ 3)
          + 2 * u : ℝ) : EReal) ≤ reducedDensity kruzikRivaDensity ζ := by
      intro ζ
      have h := kruzikRiva_affine_minorant (π := 0) hu0 hu1 (by positivity) ζ
      have h0 : pressureDensity kruzikRivaDensity 0 = kruzikRivaDensity := by
        ext F
        unfold pressureDensity kruzikRivaDensity
        split_ifs <;> simp
      rw [h0, zero_add, Real.sqrt_sq (le_of_lt hu0)] at h
      exact h
    have hq := le_quasiconvexEnvelope_of_convexOn
      (continuous_affine_colCube ((1 - u ^ 3) / 3) (2 * u))
      (convexOn_affine_colCube ((1 - u ^ 3) / 3) (2 * u)
        (by nlinarith [pow_lt_one₀ (le_of_lt hu0) hu1 (by norm_num : 3 ≠ 0)]))
      hminor (flatMat γ)
    have hval : (1 - u ^ 3) / 3 * (colNorm (col0 (flatMat γ)) ^ 3 + colNorm (col1 (flatMat γ)) ^ 3)
        + 2 * u = L := by
      simp only [colNorm_col0_flatMat, colNorm_col1_flatMat, abs_of_pos hγ_pos, L]
      ring
    rwa [hval] at hq

theorem kruzikRiva_scaled_minimizes (π : ℝ) (hπ : -1 < π) {S : Set (ℝ × ℝ)}
    (hSm : MeasurableSet S) (hS_fin : volume S < ⊤) :
    let γ : ℝ := (1 + π) ^ (-(1 : ℝ) / 6)
    IsGradMembraneMinimizer kruzikRivaDensity π S (gradMatrix (flatEmbedding γ)) ∧
    IsGradMembraneCellMinimizer kruzikRivaDensity π S (gradMatrix (flatEmbedding γ)) := by
  intro γ
  have hval := kruzikRiva_at_scaled_eq π hπ
  have hlo_all : ∀ ζ : Mat32, ((2 * Real.sqrt (1 + π) : ℝ) : EReal) ≤
      quasiconvexEnvelope (reducedDensity (pressureDensity kruzikRivaDensity π)) ζ := fun ζ =>
    le_quasiconvexEnvelope_of_convexOn continuous_const
      (convexOn_const _ convex_univ)
      (fun η => le_iInf fun a => kruzikRiva_lower_bound π hπ _) ζ
  constructor
  · intro G
    have hlhs : membraneEnergyOfGrad kruzikRivaDensity π S (gradMatrix (flatEmbedding γ)) =
        ((2 * Real.sqrt (1 + π) * (volume S).toReal : ℝ) : EReal) := by
      unfold membraneEnergyOfGrad
      simp only [gradMatrix_flatEmbedding]
      dsimp only [γ]
      rw [hval.1]
      exact setIntegralEReal_const_eq (2 * Real.sqrt (1 + π)) hS_fin
    rw [hlhs]
    exact le_setIntegralEReal_of_forall_le hS_fin (fun x _ => hlo_all (G x)) hSm
  · intro G
    have hlhs : membraneCellEnergyOfGrad kruzikRivaDensity π S (gradMatrix (flatEmbedding γ)) =
        ((2 * Real.sqrt (1 + π) * (volume S).toReal : ℝ) : EReal) := by
      unfold membraneCellEnergyOfGrad
      simp only [gradMatrix_flatEmbedding]
      dsimp only [γ]
      rw [hval.2]
      exact setIntegralEReal_const_eq (2 * Real.sqrt (1 + π)) hS_fin
    rw [hlhs]
    exact le_setIntegralEReal_of_forall_le hS_fin
      (fun x _ => (hlo_all (G x)).trans (quasiconvexEnvelope_le_quasiconvexCellEnvelope _ _)) hSm

theorem kruzikRiva_identity_minimizes_zero {S : Set (ℝ × ℝ)}
    (hSm : MeasurableSet S) (hS_fin : volume S < ⊤) :
    IsGradMembraneMinimizer kruzikRivaDensity 0 S (gradMatrix (flatEmbedding 1)) ∧
    IsMembraneMinimizer kruzikRivaDensity 0 S (flatEmbedding 1) ∧
    IsGradMembraneCellMinimizer kruzikRivaDensity 0 S (gradMatrix (flatEmbedding 1)) ∧
    IsMembraneCellMinimizer kruzikRivaDensity 0 S (flatEmbedding 1) := by
  have h := kruzikRiva_scaled_minimizes 0 (by norm_num) hSm hS_fin
  have hγ : ((1 + (0 : ℝ)) ^ (-(1 : ℝ) / 6)) = 1 := by simp
  rw [hγ] at h
  exact ⟨h.1, fun y => h.1 (gradMatrix y), h.2, fun y => h.2 (gradMatrix y)⟩

theorem kruzikRiva_identity_not_minimizer_pos {π : ℝ} (hπ : 0 < π) {S : Set (ℝ × ℝ)}
    (hSm : MeasurableSet S) (hS_pos : 0 < volume S) (hS_fin : volume S < ⊤) :
    let γ : ℝ := (1 + π) ^ (-(1 : ℝ) / 6)
    membraneEnergy kruzikRivaDensity π S (flatEmbedding γ) <
      membraneEnergy kruzikRivaDensity π S (flatEmbedding 1) ∧
    membraneCellEnergy kruzikRivaDensity π S (flatEmbedding γ) <
      membraneCellEnergy kruzikRivaDensity π S (flatEmbedding 1) ∧
    ¬ IsMembraneMinimizer kruzikRivaDensity π S (flatEmbedding 1) ∧
    ¬ IsMembraneCellMinimizer kruzikRivaDensity π S (flatEmbedding 1) := by
  intro γ
  have hS_toReal_pos : 0 < (volume S).toReal :=
    ENNReal.toReal_pos (ne_of_gt hS_pos) (ne_of_lt hS_fin)
  obtain ⟨L, hL_gt, hL_le⟩ := kruzikRiva_strict_gap_at_identity_pos hπ
  have hval := kruzikRiva_at_scaled_eq π (by linarith)
  have hEγ : membraneEnergy kruzikRivaDensity π S (flatEmbedding γ) =
      ((2 * Real.sqrt (1 + π) * (volume S).toReal : ℝ) : EReal) := by
    unfold membraneEnergy membraneEnergyOfGrad
    simp only [gradMatrix_flatEmbedding]
    dsimp only [γ]
    rw [hval.1]
    exact setIntegralEReal_const_eq _ hS_fin
  have hCγ : membraneCellEnergy kruzikRivaDensity π S (flatEmbedding γ) =
      ((2 * Real.sqrt (1 + π) * (volume S).toReal : ℝ) : EReal) := by
    unfold membraneCellEnergy membraneCellEnergyOfGrad
    simp only [gradMatrix_flatEmbedding]
    dsimp only [γ]
    rw [hval.2]
    exact setIntegralEReal_const_eq _ hS_fin
  have hE1 : ((L * (volume S).toReal : ℝ) : EReal) ≤
      membraneEnergy kruzikRivaDensity π S (flatEmbedding 1) := by
    unfold membraneEnergy membraneEnergyOfGrad
    simp only [gradMatrix_flatEmbedding]
    exact le_setIntegralEReal_of_forall_le hS_fin (fun _ _ => hL_le) hSm
  have hC1 : ((L * (volume S).toReal : ℝ) : EReal) ≤
      membraneCellEnergy kruzikRivaDensity π S (flatEmbedding 1) := by
    unfold membraneCellEnergy membraneCellEnergyOfGrad
    simp only [gradMatrix_flatEmbedding]
    exact le_setIntegralEReal_of_forall_le hS_fin
      (fun _ _ => hL_le.trans (quasiconvexEnvelope_le_quasiconvexCellEnvelope _ _)) hSm
  have hlt : ((2 * Real.sqrt (1 + π) * (volume S).toReal : ℝ) : EReal) <
      ((L * (volume S).toReal : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr (mul_lt_mul_of_pos_right hL_gt hS_toReal_pos)
  have hltE : membraneEnergy kruzikRivaDensity π S (flatEmbedding γ) <
      membraneEnergy kruzikRivaDensity π S (flatEmbedding 1) := by
    rw [hEγ]; exact lt_of_lt_of_le hlt hE1
  have hltC : membraneCellEnergy kruzikRivaDensity π S (flatEmbedding γ) <
      membraneCellEnergy kruzikRivaDensity π S (flatEmbedding 1) := by
    rw [hCγ]; exact lt_of_lt_of_le hlt hC1
  exact ⟨hltE, hltC, fun hmin => not_lt_of_ge (hmin (flatEmbedding γ)) hltE,
    fun hmin => not_lt_of_ge (hmin (flatEmbedding γ)) hltC⟩

theorem kruzikRiva_scaled_not_minimizer_zero {π : ℝ} (hπ_lo : -1 < π) (hπ_neg : π < 0)
    {S : Set (ℝ × ℝ)} (hSm : MeasurableSet S) (hS_pos : 0 < volume S) (hS_fin : volume S < ⊤) :
    let γ : ℝ := (1 + π) ^ (-(1 : ℝ) / 6)
    membraneEnergy kruzikRivaDensity 0 S (flatEmbedding 1) <
      membraneEnergy kruzikRivaDensity 0 S (flatEmbedding γ) ∧
    membraneCellEnergy kruzikRivaDensity 0 S (flatEmbedding 1) <
      membraneCellEnergy kruzikRivaDensity 0 S (flatEmbedding γ) ∧
    ¬ IsMembraneMinimizer kruzikRivaDensity 0 S (flatEmbedding γ) ∧
    ¬ IsMembraneCellMinimizer kruzikRivaDensity 0 S (flatEmbedding γ) := by
  intro γ
  have hS_toReal_pos : 0 < (volume S).toReal :=
    ENNReal.toReal_pos (ne_of_gt hS_pos) (ne_of_lt hS_fin)
  obtain ⟨L, hL_gt, hL_le⟩ := kruzikRiva_strict_gap_at_scaled_zero hπ_lo hπ_neg
  have h0_eq : pressureDensity kruzikRivaDensity 0 = kruzikRivaDensity := by
    ext F; unfold pressureDensity kruzikRivaDensity; split_ifs <;> simp
  have hval := kruzikRiva_at_scaled_eq 0 (by norm_num)
  have hγ0 : ((1 + (0 : ℝ)) ^ (-(1 : ℝ) / 6)) = 1 := by simp
  rw [hγ0, add_zero, Real.sqrt_one, mul_one] at hval
  have hE1 : membraneEnergy kruzikRivaDensity 0 S (flatEmbedding 1) =
      ((2 * (volume S).toReal : ℝ) : EReal) := by
    unfold membraneEnergy membraneEnergyOfGrad
    simp only [gradMatrix_flatEmbedding, hval.1]
    exact setIntegralEReal_const_eq 2 hS_fin
  have hC1 : membraneCellEnergy kruzikRivaDensity 0 S (flatEmbedding 1) =
      ((2 * (volume S).toReal : ℝ) : EReal) := by
    unfold membraneCellEnergy membraneCellEnergyOfGrad
    simp only [gradMatrix_flatEmbedding, hval.2]
    exact setIntegralEReal_const_eq 2 hS_fin
  have hEγ : ((L * (volume S).toReal : ℝ) : EReal) ≤
      membraneEnergy kruzikRivaDensity 0 S (flatEmbedding γ) := by
    unfold membraneEnergy membraneEnergyOfGrad
    simp only [gradMatrix_flatEmbedding, h0_eq]
    exact le_setIntegralEReal_of_forall_le hS_fin (fun _ _ => hL_le) hSm
  have hCγ : ((L * (volume S).toReal : ℝ) : EReal) ≤
      membraneCellEnergy kruzikRivaDensity 0 S (flatEmbedding γ) := by
    unfold membraneCellEnergy membraneCellEnergyOfGrad
    simp only [gradMatrix_flatEmbedding, h0_eq]
    exact le_setIntegralEReal_of_forall_le hS_fin
      (fun _ _ => hL_le.trans (quasiconvexEnvelope_le_quasiconvexCellEnvelope _ _)) hSm
  have hlt : ((2 * (volume S).toReal : ℝ) : EReal) < ((L * (volume S).toReal : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.mpr (mul_lt_mul_of_pos_right hL_gt hS_toReal_pos)
  have hltE : membraneEnergy kruzikRivaDensity 0 S (flatEmbedding 1) <
      membraneEnergy kruzikRivaDensity 0 S (flatEmbedding γ) := by
    rw [hE1]; exact lt_of_lt_of_le hlt hEγ
  have hltC : membraneCellEnergy kruzikRivaDensity 0 S (flatEmbedding 1) <
      membraneCellEnergy kruzikRivaDensity 0 S (flatEmbedding γ) := by
    rw [hC1]; exact lt_of_lt_of_le hlt hCγ
  exact ⟨hltE, hltC, fun hmin => not_lt_of_ge (hmin (flatEmbedding 1)) hltE,
    fun hmin => not_lt_of_ge (hmin (flatEmbedding 1)) hltC⟩

theorem kruzikRiva_minimizers_depend_on_pressure {π : ℝ} (hπ_lo : -1 < π) (hπ_ne : π ≠ 0)
    {S : Set (ℝ × ℝ)} (hSm : MeasurableSet S) (hS_pos : 0 < volume S) (hS_fin : volume S < ⊤) :
    ∃ y : ℝ × ℝ → Vec3,
      (IsMembraneMinimizer kruzikRivaDensity 0 S y ↔
        ¬ IsMembraneMinimizer kruzikRivaDensity π S y) ∧
      (IsMembraneCellMinimizer kruzikRivaDensity 0 S y ↔
        ¬ IsMembraneCellMinimizer kruzikRivaDensity π S y) := by
  rcases lt_or_gt_of_ne hπ_ne with hneg | hpos
  · let γ : ℝ := (1 + π) ^ (-(1 : ℝ) / 6)
    have hmin_π := kruzikRiva_scaled_minimizes π hπ_lo hSm hS_fin
    have hnot_0 := kruzikRiva_scaled_not_minimizer_zero hπ_lo hneg hSm hS_pos hS_fin
    refine ⟨flatEmbedding γ, ?_, ?_⟩
    · exact ⟨fun h0 => absurd h0 hnot_0.2.2.1,
        fun hnot => absurd (fun y => hmin_π.1 (gradMatrix y)) hnot⟩
    · exact ⟨fun h0 => absurd h0 hnot_0.2.2.2,
        fun hnot => absurd (fun y => hmin_π.2 (gradMatrix y)) hnot⟩
  · have hmin_0 := kruzikRiva_identity_minimizes_zero hSm hS_fin
    have hnot_π := kruzikRiva_identity_not_minimizer_pos hpos hSm hS_pos hS_fin
    refine ⟨flatEmbedding 1, ?_, ?_⟩
    · exact ⟨fun _ => hnot_π.2.2.1, fun _ => hmin_0.2.1⟩
    · exact ⟨fun _ => hnot_π.2.2.2, fun _ => hmin_0.2.2.2⟩

end MembranePressure
