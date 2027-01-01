module

public import AllaireCompliance.Statement
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section

open MeasureTheory Set Finset
open scoped BigOperators RealInnerProductSpace

namespace AllaireCompliance

lemma symMat_inner_eq {n : ℕ} (A B : SymMat n) :
    inner ℝ A B = ∑ i : Fin n, ∑ j : Fin n, A.1 (i, j) * B.1 (i, j) := by
  change inner ℝ A.1 B.1 = _
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  congr 1
  ext i
  congr 1
  ext j
  simp [mul_comm]

lemma symMat_norm_sq_eq {n : ℕ} (A : SymMat n) :
    ‖A‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (A.1 (i, j)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, symMat_inner_eq]
  congr 1
  ext i
  congr 1
  ext j
  ring

lemma symMat_inner_smul_left {n : ℕ} (c : ℝ) (A B : SymMat n) :
    inner ℝ (c • A) B = c * inner ℝ A B := by
  change inner ℝ (c • A.1) B.1 = c * inner ℝ A.1 B.1
  exact real_inner_smul_left A.1 B.1 c

lemma symMat_inner_smul_right {n : ℕ} (c : ℝ) (A B : SymMat n) :
    inner ℝ A (c • B) = c * inner ℝ A B := by
  change inner ℝ A.1 (c • B.1) = c * inner ℝ A.1 B.1
  exact real_inner_smul_right A.1 B.1 c

lemma symTrace_zero (n : ℕ) : symTrace (0 : SymMat n) = 0 := by
  simp [symTrace]

lemma symTrace_neg {n : ℕ} (A : SymMat n) : symTrace (-A) = -symTrace A := by
  simp [symTrace, Finset.sum_neg_distrib]

lemma symTrace_sub {n : ℕ} (A B : SymMat n) :
    symTrace (A - B) = symTrace A - symTrace B := by
  rw [sub_eq_add_neg, symTrace_add, symTrace_neg, sub_eq_add_neg]

lemma symTrace_eq_inner_symId {n : ℕ} (A : SymMat n) :
    symTrace A = inner ℝ A (symId n) := by
  rw [symMat_inner_eq, symTrace]
  congr 1
  ext i
  simp [symId]

lemma symId_norm_sq (n : ℕ) : ‖symId n‖ ^ 2 = (n : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, ← symTrace_eq_inner_symId, symTrace_symId]

lemma symId_norm (n : ℕ) : ‖symId n‖ = Real.sqrt (n : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg (symId n)), symId_norm_sq]

lemma symTrace_sq_le_mul_norm_sq {n : ℕ} (A : SymMat n) :
    (symTrace A) ^ 2 ≤ (n : ℝ) * ‖A‖ ^ 2 := by
  rw [symTrace_eq_inner_symId]
  have hcs := abs_real_inner_le_norm A (symId n)
  have hsq : |inner ℝ A (symId n)| ^ 2 ≤ (‖A‖ * ‖symId n‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [sq_abs, mul_pow, symId_norm_sq] at hsq
  linarith

lemma abs_symTrace_le {n : ℕ} (A : SymMat n) :
    |symTrace A| ≤ Real.sqrt (n : ℝ) * ‖A‖ := by
  rw [symTrace_eq_inner_symId, mul_comm, ← symId_norm]
  exact abs_real_inner_le_norm A (symId n)

lemma continuous_symTrace {n : ℕ} : Continuous (symTrace (n := n)) := by
  have h : (symTrace (n := n)) = fun A => inner ℝ A (symId n) := by
    ext A
    exact symTrace_eq_inner_symId A
  rw [h]
  exact continuous_id.inner continuous_const

def muA : ℝ := 1 / 6

def kappaA (n : ℕ) : ℝ := 1 / (3 * (n : ℝ))

def muB : ℝ := 1 / 2

def kappaB (n : ℕ) : ℝ := 1 / (n : ℝ)

def ell : ℝ := -1

lemma muA_pos : 0 < muA := by
  unfold muA
  norm_num

lemma muA_lt_muB : muA < muB := by
  unfold muA muB
  norm_num

lemma kappaA_pos {n : ℕ} (hn : 2 ≤ n) : 0 < kappaA n := by
  unfold kappaA
  have : (0 : ℝ) < (n : ℝ) := by positivity
  positivity

lemma kappaA_lt_kappaB {n : ℕ} (hn : 2 ≤ n) : kappaA n < kappaB n := by
  unfold kappaA kappaB
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [div_lt_div_iff₀ (by positivity) hnpos]
  nlinarith

lemma isotropicCompliance_A {n : ℕ} (hn : n ≠ 0) (τ : SymMat n) :
    isotropicCompliance n muA (kappaA n) τ = (3 : ℝ) • τ := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  ext ⟨i, j⟩
  simp only [isotropicCompliance, muA, kappaA, Submodule.coe_add, Submodule.coe_smul,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hnR]
  ring

lemma isotropicCompliance_B {n : ℕ} (hn : n ≠ 0) (τ : SymMat n) :
    isotropicCompliance n muB (kappaB n) τ = τ := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  ext ⟨i, j⟩
  simp only [isotropicCompliance, muB, kappaB, Submodule.coe_add, Submodule.coe_smul,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hnR]
  ring

lemma complianceEnergy_A {n : ℕ} (hn : n ≠ 0) (τ : SymMat n) :
    complianceEnergy n muA (kappaA n) τ = 3 * ‖τ‖ ^ 2 := by
  rw [complianceEnergy, isotropicCompliance_A hn, symMat_inner_smul_left,
    real_inner_self_eq_norm_sq]

lemma complianceEnergy_B {n : ℕ} (hn : n ≠ 0) (τ : SymMat n) :
    complianceEnergy n muB (kappaB n) τ = ‖τ‖ ^ 2 := by
  rw [complianceEnergy, isotropicCompliance_B hn, real_inner_self_eq_norm_sq]

def phiWell {n : ℕ} (τ : SymMat n) : ℝ :=
  min (2 * ‖τ‖ ^ 2 - 1) 0

lemma twoPhaseIntegrand_eq {n : ℕ} (hn : n ≠ 0) (τ : SymMat n) :
    twoPhaseIntegrand n muA (kappaA n) muB (kappaB n) ell τ =
      min (3 * ‖τ‖ ^ 2 - 1) (‖τ‖ ^ 2) := by
  rw [twoPhaseIntegrand, complianceEnergy_A hn, complianceEnergy_B hn, ell]
  ring_nf

lemma twoPhaseIntegrand_eq_add_phiWell {n : ℕ} (hn : n ≠ 0) (τ : SymMat n) :
    twoPhaseIntegrand n muA (kappaA n) muB (kappaB n) ell τ =
      ‖τ‖ ^ 2 + phiWell τ := by
  rw [twoPhaseIntegrand_eq hn, phiWell, add_min]
  congr 1 <;> ring

lemma phiWell_nonpos {n : ℕ} (τ : SymMat n) : phiWell τ ≤ 0 :=
  min_le_right _ _

lemma neg_one_le_phiWell {n : ℕ} (τ : SymMat n) : (-1 : ℝ) ≤ phiWell τ := by
  unfold phiWell
  refine le_min ?_ (by norm_num)
  nlinarith [sq_nonneg ‖τ‖]

lemma phiWell_sub_le {n : ℕ} (τ₁ τ₂ : SymMat n) :
    phiWell τ₂ - phiWell τ₁ ≤ 2 * Real.sqrt 2 * ‖τ₁ - τ₂‖ := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv_pos : 0 < 1 / Real.sqrt 2 := by positivity
  have hnorm : ‖τ₂‖ - ‖τ₁‖ ≤ ‖τ₁ - τ₂‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le τ₂ τ₁
  by_cases h1 : 2 * ‖τ₁‖ ^ 2 - 1 ≤ 0
  · have hφ1 : phiWell τ₁ = 2 * ‖τ₁‖ ^ 2 - 1 := min_eq_left h1
    have hnorm1 : ‖τ₁‖ ≤ 1 / Real.sqrt 2 := by
      have hsq : ‖τ₁‖ ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
        rw [div_pow, one_pow, hsq2]
        linarith
      nlinarith [norm_nonneg τ₁]
    by_cases h2 : 2 * ‖τ₂‖ ^ 2 - 1 ≤ 0
    · have hφ2 : phiWell τ₂ = 2 * ‖τ₂‖ ^ 2 - 1 := min_eq_left h2
      have hnorm2 : ‖τ₂‖ ≤ 1 / Real.sqrt 2 := by
        have hsq : ‖τ₂‖ ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
          rw [div_pow, one_pow, hsq2]
          linarith
        nlinarith [norm_nonneg τ₂]
      rw [hφ2, hφ1]
      have hsum : ‖τ₂‖ + ‖τ₁‖ ≤ Real.sqrt 2 := by
        have h12 : 1 / Real.sqrt 2 + 1 / Real.sqrt 2 = Real.sqrt 2 := by
          field_simp [hs2.ne']
          linarith [hsq2]
        linarith
      by_cases hle : ‖τ₂‖ ≤ ‖τ₁‖
      · have : 2 * ‖τ₂‖ ^ 2 - 1 - (2 * ‖τ₁‖ ^ 2 - 1) ≤ 0 := by
          nlinarith [norm_nonneg τ₁, norm_nonneg τ₂]
        have : 0 ≤ 2 * Real.sqrt 2 * ‖τ₁ - τ₂‖ := by positivity
        linarith
      · push Not at hle
        have hdiff : 2 * ‖τ₂‖ ^ 2 - 1 - (2 * ‖τ₁‖ ^ 2 - 1) =
            2 * (‖τ₂‖ + ‖τ₁‖) * (‖τ₂‖ - ‖τ₁‖) := by ring
        rw [hdiff]
        nlinarith [norm_nonneg τ₁, norm_nonneg τ₂]
    · push Not at h2
      have hφ2 : phiWell τ₂ = 0 := min_eq_right (le_of_lt h2)
      have hnorm2 : 1 / Real.sqrt 2 ≤ ‖τ₂‖ := by
        have hsq : (1 / Real.sqrt 2) ^ 2 ≤ ‖τ₂‖ ^ 2 := by
          rw [div_pow, one_pow, hsq2]
          linarith
        nlinarith [norm_nonneg τ₂]
      rw [hφ2, hφ1]
      have hdiff : 0 - (2 * ‖τ₁‖ ^ 2 - 1) =
          2 * (1 / Real.sqrt 2 + ‖τ₁‖) * (1 / Real.sqrt 2 - ‖τ₁‖) := by
        have : 2 * (1 / Real.sqrt 2) ^ 2 = 1 := by
          rw [div_pow, one_pow, hsq2]
          norm_num
        nlinarith
      rw [hdiff]
      have hsum : 1 / Real.sqrt 2 + ‖τ₁‖ ≤ Real.sqrt 2 := by
        have h12 : 1 / Real.sqrt 2 + 1 / Real.sqrt 2 = Real.sqrt 2 := by
          field_simp [hs2.ne']
          linarith [hsq2]
        linarith
      have hle' : 1 / Real.sqrt 2 - ‖τ₁‖ ≤ ‖τ₁ - τ₂‖ := by linarith
      have hnn : 0 ≤ 1 / Real.sqrt 2 - ‖τ₁‖ := by linarith
      nlinarith
  · push Not at h1
    have hφ1 : phiWell τ₁ = 0 := min_eq_right (le_of_lt h1)
    rw [hφ1, sub_zero]
    exact (phiWell_nonpos τ₂).trans (by positivity)

lemma abs_phiWell_sub_le {n : ℕ} (τ₁ τ₂ : SymMat n) :
    |phiWell τ₁ - phiWell τ₂| ≤ 2 * Real.sqrt 2 * ‖τ₁ - τ₂‖ := by
  rw [abs_sub_le_iff]
  constructor
  · rw [norm_sub_rev]
    exact phiWell_sub_le τ₂ τ₁
  · exact phiWell_sub_le τ₁ τ₂

lemma complex_trace_sq_le_of_mul_vec_eq_zero {n : ℕ}
    (M : Fin n → Fin n → ℂ) (k : Fin n → ℝ) (hk : ∃ j, k j ≠ 0)
    (hMk : ∀ i, ∑ j : Fin n, M i j * (k j : ℂ) = 0) :
    ‖∑ i : Fin n, M i i‖ ^ 2 ≤
      ((n : ℝ) - 1) * ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2 := by
  have hS_pos : 0 < ∑ j : Fin n, (k j) ^ 2 := by
    obtain ⟨j₀, hj₀⟩ := hk
    exact Finset.sum_pos' (fun j _ => sq_nonneg (k j))
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
  let s : ℝ := Real.sqrt (∑ j : Fin n, (k j) ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hS_pos
  have hs_sq : s ^ 2 = ∑ j : Fin n, (k j) ^ 2 := Real.sq_sqrt hS_pos.le
  let v : Fin n → ℝ := fun j => k j / s
  have hv_sq : ∑ j : Fin n, (v j) ^ 2 = 1 := by
    have : ∑ j : Fin n, (k j / s) ^ 2 = (∑ j : Fin n, (k j) ^ 2) / s ^ 2 := by
      simp_rw [div_pow, ← Finset.sum_div]
    rw [show (∑ j : Fin n, (v j) ^ 2) = ∑ j : Fin n, (k j / s) ^ 2 from rfl, this, hs_sq,
      div_self hS_pos.ne']
  have hMv : ∀ i : Fin n, ∑ j : Fin n, M i j * (v j : ℂ) = 0 := by
    intro i
    have : ∑ j : Fin n, M i j * (v j : ℂ) =
        (∑ j : Fin n, M i j * (k j : ℂ)) * ((s : ℂ)⁻¹) := by
      rw [Finset.sum_mul]
      congr 1
      ext j
      simp [v, div_eq_mul_inv, mul_assoc]
    rw [this, hMk i, zero_mul]
  let P : Fin n × Fin n → ℝ := fun p => (if p.1 = p.2 then 1 else 0) - v p.1 * v p.2
  have hP_sum : ∑ p : Fin n × Fin n, (P p) ^ 2 = (n : ℝ) - 1 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ i : Fin n, ∑ j : Fin n, (P (i, j)) ^ 2 =
        1 - 2 * (v i) ^ 2 + (v i) ^ 2 * ∑ j : Fin n, (v j) ^ 2 := by
      intro i
      have hexp : ∀ j : Fin n, (P (i, j)) ^ 2 =
          (if i = j then (1 : ℝ) else 0) - (if i = j then 2 * (v i) ^ 2 else 0) +
            (v i) ^ 2 * (v j) ^ 2 := by
        intro j
        by_cases hij : i = j
        · subst hij
          simp [P]
          ring
        · simp [P, hij]
          ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    simp_rw [h1, hv_sq, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hv_sq]
    simp
    ring
  have htr : ∑ i : Fin n, M i i = ∑ p : Fin n × Fin n, M p.1 p.2 * (P p : ℂ) := by
    rw [Fintype.sum_prod_type]
    symm
    have hrow : ∀ i : Fin n, ∑ j : Fin n, M i j * (P (i, j) : ℂ) = M i i := by
      intro i
      have hexp : ∀ j : Fin n, M i j * (P (i, j) : ℂ) =
          (if i = j then M i i else 0) - (v i : ℂ) * (M i j * (v j : ℂ)) := by
        intro j
        by_cases hij : i = j
        · subst hij
          simp [P]
          ring
        · simp [P, hij]
          ring
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hMv i, mul_zero, sub_zero]
      simp
    simp_rw [hrow]
  have htri : ‖∑ i : Fin n, M i i‖ ≤ ∑ p : Fin n × Fin n, ‖M p.1 p.2‖ * |P p| := by
    rw [htr]
    calc
      ‖∑ p : Fin n × Fin n, M p.1 p.2 * (P p : ℂ)‖
          ≤ ∑ p : Fin n × Fin n, ‖M p.1 p.2 * (P p : ℂ)‖ := norm_sum_le _ _
      _ = ∑ p : Fin n × Fin n, ‖M p.1 p.2‖ * |P p| := by
          congr 1
          ext p
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsq1 : ‖∑ i : Fin n, M i i‖ ^ 2 ≤ (∑ p : Fin n × Fin n, ‖M p.1 p.2‖ * |P p|) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin n × Fin n => ‖M p.1 p.2‖) (fun p : Fin n × Fin n => |P p|)
  have hP_abs : ∑ p : Fin n × Fin n, |P p| ^ 2 = (n : ℝ) - 1 := by
    simp_rw [sq_abs]
    exact hP_sum
  have hM_sum : ∑ p : Fin n × Fin n, ‖M p.1 p.2‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2 :=
    Fintype.sum_prod_type _
  rw [hP_abs, hM_sum] at hcs
  linarith

def interiorMinorant (n : ℕ) (lam : ℝ) (τtilde τ : SymMat n) : ℝ :=
  ‖τtilde‖ ^ 2 + 2 * inner ℝ τtilde (τ - τtilde) + lam * ‖τ - τtilde‖ ^ 2 +
    (1 - lam) * (‖τ - τtilde‖ ^ 2 - (1 / ((n : ℝ) - 1)) * (symTrace (τ - τtilde)) ^ 2)

lemma interiorMinorant_le_twoPhaseIntegrand {n : ℕ} (hn : 2 ≤ n) {lam : ℝ}
    (hlam1 : lam < 1) {τtilde : SymMat n}
    (htr : 1 ≤ (2 * (1 - lam)) / (2 * ((n : ℝ) - 1) + (n : ℝ) * (1 - lam)) *
      (symTrace τtilde) ^ 2)
    (τ : SymMat n) :
    interiorMinorant n lam τtilde τ ≤
      twoPhaseIntegrand n muA (kappaA n) muB (kappaB n) ell τ := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h1lam : 0 < 1 - lam := by linarith
  rw [twoPhaseIntegrand_eq hn0]
  set ξ : SymMat n := τ - τtilde
  have hτeq : τ = τtilde + ξ := by simp [ξ]
  have hnorm_τ : ‖τ‖ ^ 2 = ‖τtilde‖ ^ 2 + 2 * inner ℝ τtilde ξ + ‖ξ‖ ^ 2 := by
    rw [hτeq, norm_add_sq_real]
  refine le_min ?_ ?_
  · have hcs : (symTrace τ) ^ 2 ≤ (n : ℝ) * ‖τ‖ ^ 2 := symTrace_sq_le_mul_norm_sq τ
    have htr_sum : symTrace τ = symTrace τtilde + symTrace ξ := by
      rw [hτeq, symTrace_add]
    have hdiff : 3 * ‖τ‖ ^ 2 - 1 - interiorMinorant n lam τtilde τ =
        2 * ‖τ‖ ^ 2 + ((1 - lam) / ((n : ℝ) - 1)) * (symTrace ξ) ^ 2 - 1 := by
      unfold interiorMinorant
      change 3 * ‖τ‖ ^ 2 - 1 -
        (‖τtilde‖ ^ 2 + 2 * inner ℝ τtilde ξ + lam * ‖ξ‖ ^ 2 +
          (1 - lam) * (‖ξ‖ ^ 2 - 1 / ((n : ℝ) - 1) * (symTrace ξ) ^ 2)) = _
      rw [hnorm_τ]
      ring
    have h1 : 2 / (n : ℝ) * (symTrace τtilde + symTrace ξ) ^ 2 ≤ 2 * ‖τ‖ ^ 2 := by
      rw [← htr_sum]
      have : (symTrace τ) ^ 2 / (n : ℝ) ≤ ‖τ‖ ^ 2 := (div_le_iff₀ hnR).mpr (by linarith)
      linarith [show 2 / (n : ℝ) * (symTrace τ) ^ 2 = 2 * ((symTrace τ) ^ 2 / (n : ℝ)) by ring]
    let A0 : ℝ := 2 / (n : ℝ)
    let B0 : ℝ := (1 - lam) / ((n : ℝ) - 1)
    have hA0 : 0 < A0 := by positivity
    have hB0 : 0 < B0 := by positivity
    have hAB_pos : 0 < A0 + B0 := by positivity
    have hcomp : A0 * (symTrace τtilde + symTrace ξ) ^ 2 + B0 * (symTrace ξ) ^ 2 =
        (A0 + B0) * (symTrace ξ + A0 / (A0 + B0) * symTrace τtilde) ^ 2 +
          (A0 * B0 / (A0 + B0)) * (symTrace τtilde) ^ 2 := by
      field_simp [hAB_pos.ne']
      ring
    have hratio : A0 * B0 / (A0 + B0) =
        (2 * (1 - lam)) / (2 * ((n : ℝ) - 1) + (n : ℝ) * (1 - lam)) := by
      dsimp only [A0, B0]
      have hden : 2 * ((n : ℝ) - 1) + (n : ℝ) * (1 - lam) ≠ 0 := by positivity
      field_simp [hnR.ne', hn1.ne', hden]
    have hsq_nn : 0 ≤ (A0 + B0) * (symTrace ξ + A0 / (A0 + B0) * symTrace τtilde) ^ 2 :=
      mul_nonneg hAB_pos.le (sq_nonneg _)
    rw [hratio] at hcomp
    dsimp only [A0, B0] at hcomp hsq_nn
    linarith [hdiff, h1, hcomp, hsq_nn, htr]
  · have hdiff : ‖τ‖ ^ 2 - interiorMinorant n lam τtilde τ =
        ((1 - lam) / ((n : ℝ) - 1)) * (symTrace ξ) ^ 2 := by
      unfold interiorMinorant
      change ‖τ‖ ^ 2 -
        (‖τtilde‖ ^ 2 + 2 * inner ℝ τtilde ξ + lam * ‖ξ‖ ^ 2 +
          (1 - lam) * (‖ξ‖ ^ 2 - 1 / ((n : ℝ) - 1) * (symTrace ξ) ^ 2)) = _
      rw [hnorm_τ]
      ring
    have hnn : 0 ≤ ((1 - lam) / ((n : ℝ) - 1)) * (symTrace ξ) ^ 2 := by positivity
    linarith

def collarMinorant {n : ℕ} (eps : ℝ) (τ₀ τ : SymMat n) : ℝ :=
  ‖τ₀‖ ^ 2 + 2 * inner ℝ τ₀ (τ - τ₀) + (1 - eps) * ‖τ - τ₀‖ ^ 2

lemma collarMinorant_le_twoPhaseIntegrand {n : ℕ} (hn : n ≠ 0) {eps : ℝ}
    (heps : 0 < eps) {τ₀ : SymMat n} (hτ₀ : (2 + eps) / (2 * eps) ≤ ‖τ₀‖ ^ 2)
    (τ : SymMat n) :
    collarMinorant eps τ₀ τ ≤
      twoPhaseIntegrand n muA (kappaA n) muB (kappaB n) ell τ := by
  rw [twoPhaseIntegrand_eq hn]
  set ξ : SymMat n := τ - τ₀
  have hτeq : τ = τ₀ + ξ := by simp [ξ]
  have hnorm_τ : ‖τ‖ ^ 2 = ‖τ₀‖ ^ 2 + 2 * inner ℝ τ₀ ξ + ‖ξ‖ ^ 2 := by
    rw [hτeq, norm_add_sq_real]
  refine le_min ?_ ?_
  · have h2e : 0 < 2 + eps := by linarith
    have hsq_vec : 0 ≤ ‖ξ + (2 / (2 + eps)) • τ₀‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity),
      symMat_inner_smul_right, real_inner_comm] at hsq_vec
    have hmul : 0 ≤ (2 + eps) * (‖ξ‖ ^ 2 + 2 * (2 / (2 + eps) * inner ℝ τ₀ ξ) +
        (2 / (2 + eps) * ‖τ₀‖) ^ 2) := mul_nonneg h2e.le hsq_vec
    have halg : (2 + eps) * (‖ξ‖ ^ 2 + 2 * (2 / (2 + eps) * inner ℝ τ₀ ξ) +
        (2 / (2 + eps) * ‖τ₀‖) ^ 2) + (2 * eps / (2 + eps)) * ‖τ₀‖ ^ 2 - 1 =
        3 * ‖τ‖ ^ 2 - 1 - collarMinorant eps τ₀ τ := by
      unfold collarMinorant
      change _ = 3 * ‖τ‖ ^ 2 - 1 - (‖τ₀‖ ^ 2 + 2 * inner ℝ τ₀ ξ + (1 - eps) * ‖ξ‖ ^ 2)
      rw [hnorm_τ]
      field_simp [h2e.ne']
      ring
    have hbound : 1 ≤ (2 * eps / (2 + eps)) * ‖τ₀‖ ^ 2 := by
      have h1 : 2 + eps ≤ ‖τ₀‖ ^ 2 * (2 * eps) :=
        (div_le_iff₀ (show 0 < 2 * eps by positivity)).mp hτ₀
      rw [div_mul_eq_mul_div, le_div_iff₀ h2e]
      linarith
    linarith
  · unfold collarMinorant
    change ‖τ₀‖ ^ 2 + 2 * inner ℝ τ₀ ξ + (1 - eps) * ‖ξ‖ ^ 2 ≤ ‖τ‖ ^ 2
    rw [hnorm_τ]
    nlinarith [sq_nonneg ‖ξ‖]

def paramT (n : ℕ) : ℝ := Real.sqrt ((3 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2))

def paramC (n : ℕ) : ℝ := (2 / 3) * paramT n

def paramLam (n : ℕ) : ℝ := 1 / (4 * (n : ℝ))

def paramEpsM (n : ℕ) : ℝ := 1 / (8 * (n : ℝ))

def paramR (n : ℕ) : ℝ := 1 + 1 / (4 * (n : ℝ) ^ 2)

lemma paramT_sq {n : ℕ} (hn : 2 ≤ n) :
    (paramT n) ^ 2 = (3 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2) := by
  unfold paramT
  apply Real.sq_sqrt
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnum : (0 : ℝ) < 3 * (n : ℝ) - 1 := by linarith
  positivity

lemma paramT_pos {n : ℕ} (hn : 2 ≤ n) : 0 < paramT n := by
  unfold paramT
  apply Real.sqrt_pos.mpr
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnum : (0 : ℝ) < 3 * (n : ℝ) - 1 := by linarith
  positivity

lemma interior_threshold_strict {n : ℕ} (hn : 2 ≤ n) :
    1 < (2 * (1 - paramLam n)) / (2 * ((n : ℝ) - 1) + (n : ℝ) * (1 - paramLam n)) *
      ((n : ℝ) * paramT n) ^ 2 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  rw [mul_pow, paramT_sq hn]
  unfold paramLam
  have hden_eq : 2 * ((n : ℝ) - 1) + (n : ℝ) * (1 - 1 / (4 * (n : ℝ))) =
      (3 * (4 * (n : ℝ) - 3)) / 4 := by
    field_simp [hn0]
    ring
  have hnum_eq : 2 * (1 - 1 / (4 * (n : ℝ))) = (4 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by
    field_simp [hn0]
    ring
  rw [hden_eq, hnum_eq]
  have h43 : 4 * (n : ℝ) - 3 ≠ 0 := by linarith
  have heq : ((4 * (n : ℝ) - 1) / (2 * (n : ℝ))) / ((3 * (4 * (n : ℝ) - 3)) / 4) *
      ((n : ℝ) ^ 2 * ((3 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2))) =
      ((4 * (n : ℝ) - 1) * (3 * (n : ℝ) - 1)) / (3 * (n : ℝ) * (4 * (n : ℝ) - 3)) := by
    field_simp [hn0, h43]
    ring
  rw [heq, one_lt_div (by nlinarith)]
  nlinarith

lemma paramR_pow_sub_one_lt {n : ℕ} (hn : 2 ≤ n) :
    (paramR n) ^ n - 1 < 3 / (2 * (3 * (n : ℝ) - 1)) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : paramR n ≤ Real.exp (1 / (4 * (n : ℝ) ^ 2)) := by
    unfold paramR
    linarith [Real.add_one_le_exp (1 / (4 * (n : ℝ) ^ 2))]
  have hpow : (paramR n) ^ n ≤ Real.exp (1 / (4 * (n : ℝ))) := by
    calc
      (paramR n) ^ n ≤ (Real.exp (1 / (4 * (n : ℝ) ^ 2))) ^ n :=
        pow_le_pow_left₀ (by unfold paramR; positivity) h1 n
      _ = Real.exp ((n : ℝ) * (1 / (4 * (n : ℝ) ^ 2))) := by
        rw [← Real.exp_natCast_mul]
      _ = Real.exp (1 / (4 * (n : ℝ))) := by
        congr 1
        have hn0 : (n : ℝ) ≠ 0 := by linarith
        field_simp [hn0]
  have hexp_neg : 1 - 1 / (4 * (n : ℝ)) ≤ Real.exp (-(1 / (4 * (n : ℝ)))) := by
    linarith [Real.add_one_le_exp (-(1 / (4 * (n : ℝ))))]
  have hpos_den : 0 < 1 - 1 / (4 * (n : ℝ)) := by
    have : 1 / (4 * (n : ℝ)) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hexp_le : Real.exp (1 / (4 * (n : ℝ))) ≤ 1 / (1 - 1 / (4 * (n : ℝ))) := by
    rw [le_div_iff₀ hpos_den]
    have hmul : Real.exp (1 / (4 * (n : ℝ))) * (1 - 1 / (4 * (n : ℝ))) ≤
        Real.exp (1 / (4 * (n : ℝ))) * Real.exp (-(1 / (4 * (n : ℝ)))) :=
      mul_le_mul_of_nonneg_left hexp_neg (Real.exp_pos _).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    exact hmul
  have hfrac : 1 / (1 - 1 / (4 * (n : ℝ))) - 1 = 1 / (4 * (n : ℝ) - 1) := by
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have h41 : 4 * (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hn0, h41, hpos_den.ne']
    ring
  have hlt : 1 / (4 * (n : ℝ) - 1) < 3 / (2 * (3 * (n : ℝ) - 1)) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  linarith

lemma core_shift_drop {n : ℕ} (hn : 2 ≤ n) :
    twoPhaseIntegrand n muA (kappaA n) muB (kappaB n) ell
        ((paramT n - paramC n) • symId n) -
      ‖paramT n • symId n‖ ^ 2 -
      2 * inner ℝ (paramT n • symId n) (-(paramC n • symId n)) ≤
      -(1 / (3 * (n : ℝ))) := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [twoPhaseIntegrand_eq hn0]
  have hle : min (3 * ‖(paramT n - paramC n) • symId n‖ ^ 2 - 1)
      (‖(paramT n - paramC n) • symId n‖ ^ 2) ≤
      3 * ‖(paramT n - paramC n) • symId n‖ ^ 2 - 1 := by
    exact min_le_left _ _
  have hnorm1 : ‖(paramT n - paramC n) • symId n‖ ^ 2 =
      (paramT n - paramC n) ^ 2 * (n : ℝ) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, symId_norm_sq]
  have hnorm2 : ‖paramT n • symId n‖ ^ 2 = (paramT n) ^ 2 * (n : ℝ) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, symId_norm_sq]
  have hinner : inner ℝ (paramT n • symId n) (-(paramC n • symId n)) =
      -(paramT n * paramC n * (n : ℝ)) := by
    rw [inner_neg_right, symMat_inner_smul_left, symMat_inner_smul_right,
      real_inner_self_eq_norm_sq, symId_norm_sq]
    ring
  rw [hnorm1] at hle ⊢
  rw [hnorm2, hinner]
  have heq : 3 * ((paramT n - paramC n) ^ 2 * (n : ℝ)) - 1 - (paramT n) ^ 2 * (n : ℝ) -
      2 * -(paramT n * paramC n * (n : ℝ)) = -(1 / (3 * (n : ℝ))) := by
    unfold paramC
    have ht2 := paramT_sq hn
    have h1 : 3 * ((paramT n - 2 / 3 * paramT n) ^ 2 * (n : ℝ)) - 1 - (paramT n) ^ 2 * (n : ℝ) -
        2 * -(paramT n * (2 / 3 * paramT n) * (n : ℝ)) =
        (2 / 3) * (n : ℝ) * (paramT n) ^ 2 - 1 := by ring
    rw [h1, ht2]
    have hn0R : (n : ℝ) ≠ 0 := by linarith
    field_simp [hn0R]
    ring
  linarith

lemma outer_shift_cost {n : ℕ} (hn : 2 ≤ n) (τ₀ : SymMat n) :
    twoPhaseIntegrand n muA (kappaA n) muB (kappaB n) ell
        (τ₀ - paramC n • symId n) -
      ‖τ₀‖ ^ 2 - 2 * inner ℝ τ₀ (-(paramC n • symId n)) ≤
      (2 * (3 * (n : ℝ) - 1)) / (9 * (n : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [twoPhaseIntegrand_eq hn0]
  have hle : min (3 * ‖τ₀ - paramC n • symId n‖ ^ 2 - 1) (‖τ₀ - paramC n • symId n‖ ^ 2) ≤
      ‖τ₀ - paramC n • symId n‖ ^ 2 := by
    exact min_le_right _ _
  have hexp : ‖τ₀ - paramC n • symId n‖ ^ 2 - ‖τ₀‖ ^ 2 -
      2 * inner ℝ τ₀ (-(paramC n • symId n)) = ‖paramC n • symId n‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_neg_right]
    ring
  have hnorm : ‖paramC n • symId n‖ ^ 2 = (2 * (3 * (n : ℝ) - 1)) / (9 * (n : ℝ)) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, symId_norm_sq]
    unfold paramC
    rw [mul_pow, paramT_sq hn]
    have hn0R : (n : ℝ) ≠ 0 := by linarith
    field_simp [hn0R]
    ring
  linarith

end AllaireCompliance
