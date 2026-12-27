module

public import Conway99.EvenNeighbor

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Matrix Complex

variable {n : ℕ}

structure OddSevenData (Q R : Matrix (Fin n) (Fin n) ℤ) (ω : Fin n → ℤ) : Prop where
  form : SevenForm Q R
  char : ∀ x, (2 : ℤ) ∣ x ⬝ᵥ (Q *ᵥ x) - ω ⬝ᵥ (Q *ᵥ x)
  norm : ω ⬝ᵥ (Q *ᵥ ω) % 8 = 2

theorem OddSevenData.det_cases (hn : n % 8 = 6) {Q R : Matrix (Fin n) (Fin n) ℤ} {ω : Fin n → ℤ}
    (h : OddSevenData Q R ω) : 0 < Q.det ∧ Q.det ≠ 1 ∧ Q.det ≠ 7 := by
  have hN : ω ⬝ᵥ (Q *ᵥ ω) = 8 * ((ω ⬝ᵥ (Q *ᵥ ω)) / 8) + 2 := by
    have := h.norm
    omega
  obtain ⟨E, RE, hE, hdet⟩ := even_neighbor h.form h.char hN
  have hmil := milgram hE.even hE.pd
  rw [exp_four_mod_eight (by omega)] at hmil
  rw [← hdet]
  refine ⟨hmil.1, ?_, ?_⟩
  · intro h1
    have h2 := gauss_of_det_one hE.even (by rw [h1]; rfl)
    rw [hmil.2, h1] at h2
    norm_num at h2
  · intro h7
    rcases gauss_of_det_seven hE (by rw [h7]; rfl) with h1 | h1
    · rw [hmil.2, h7] at h1
      have h2 := congrArg Complex.re h1
      simp at h2
      have : 0 < Real.sqrt 7 := by positivity
      linarith
    · rw [hmil.2, h7] at h1
      have h2 := congrArg Complex.re h1
      simp at h2

theorem int_mat_cast_eq {A B : Matrix (Fin n) (Fin n) ℤ} (h : toRat A = toRat B) : A = B := by
  ext i j
  have := congrFun (congrFun h i) j
  simpa [toRat] using this

theorem quad_toRat (M : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ) :
    ((x ⬝ᵥ (M *ᵥ y) : ℤ) : ℚ) = ratVec x ⬝ᵥ (toRat M *ᵥ ratVec y) := by
  rw [← ratVec_mulVec]
  simp [ratVec, dotProduct]

theorem OddSevenData.transfer {Q R Q₁ R₁ : Matrix (Fin n) (Fin n) ℤ} {ω : Fin n → ℤ}
    (h : OddSevenData Q R ω) (h₁ : SevenForm Q₁ R₁) {K : Matrix (Fin n) (Fin n) ℚ}
    {Kinv K₇ : Matrix (Fin n) (Fin n) ℤ} (hQ₁ : toRat Q₁ = Kᵀ * toRat Q * K)
    (hK : K * toRat Kinv = 1) (hK₇ : toRat K₇ = (7 : ℚ) • K) :
    OddSevenData Q₁ R₁ (Kinv *ᵥ ω) := by
  have hback : toRat Kinvᵀ * toRat Q₁ * toRat Kinv = toRat Q := by
    rw [hQ₁, toRat_transpose]
    calc (toRat Kinv)ᵀ * (Kᵀ * toRat Q * K) * toRat Kinv
        = (K * toRat Kinv)ᵀ * toRat Q * (K * toRat Kinv) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = toRat Q := by rw [hK, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hpair : ∀ x y : Fin n → ℤ, x ⬝ᵥ (Q *ᵥ y) = (Kinv *ᵥ x) ⬝ᵥ (Q₁ *ᵥ (Kinv *ᵥ y)) := by
    intro x y
    have : ((x ⬝ᵥ (Q *ᵥ y) : ℤ) : ℚ) = (((Kinv *ᵥ x) ⬝ᵥ (Q₁ *ᵥ (Kinv *ᵥ y)) : ℤ) : ℚ) := by
      rw [quad_toRat, quad_toRat, ← hback, ratVec_mulVec, ratVec_mulVec, ← mulVec_mulVec,
        ← mulVec_mulVec, dotProduct_mulVec, toRat_transpose, vecMul_transpose]
    exact_mod_cast this
  have hKK : toRat (Kinv * K₇) = (7 : ℚ) • 1 := by
    rw [toRat_mul, hK₇, Matrix.mul_smul, mul_eq_one_comm.mp hK]
  have hKK' : Kinv * K₇ = (7 : ℤ) • 1 := by
    apply int_mat_cast_eq
    rw [hKK]
    ext i j
    simp only [toRat, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  refine ⟨h₁, fun x => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := h.char (K₇ *ᵥ x)
    have h1 : Kinv *ᵥ (K₇ *ᵥ x) = (7 : ℤ) • x := by
      rw [mulVec_mulVec, hKK', smul_mulVec, one_mulVec]
    rw [hpair, hpair ω, h1] at ht
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at ht
    refine ⟨t - 24 * (x ⬝ᵥ (Q₁ *ᵥ x)) + 3 * ((Kinv *ᵥ ω) ⬝ᵥ (Q₁ *ᵥ x)), ?_⟩
    linarith
  · rw [← hpair]
    exact h.norm

theorem OddSevenData.step {Q R : Matrix (Fin n) (Fin n) ℤ} {ω : Fin n → ℤ} (h : OddSevenData Q R ω)
    (y : Fin n → ℤ) (hy : (7 : ℤ) ∣ y ⬝ᵥ (R *ᵥ y)) (j : Fin n) (hj : ¬ (7 : ℤ) ∣ (R *ᵥ y) j) :
    ∃ (Q₁ R₁ : Matrix (Fin n) (Fin n) ℤ) (K : Matrix (Fin n) (Fin n) ℚ)
      (Kinv : Matrix (Fin n) (Fin n) ℤ), OddSevenData Q₁ R₁ (Kinv *ᵥ ω) ∧
      toRat Q₁ = Kᵀ * toRat Q * K ∧ K * toRat Kinv = 1 ∧ Q.det = 49 * Q₁.det := by
  obtain ⟨Q₁, R₁, K, Kinv, h₁, hQ₁, hK, hdet, K₇, hK₇⟩ := form_descent_step h.form y hy j hj
  exact ⟨Q₁, R₁, K, Kinv, h.transfer h₁ hQ₁ hK hK₇, hQ₁, hK, hdet⟩

theorem OddSevenData.descent (hn : n % 8 = 6) (k : ℕ) :
    ∀ {Q R : Matrix (Fin n) (Fin n) ℤ} {ω : Fin n → ℤ}, OddSevenData Q R ω → Q.det = 7 ^ k →
      Even k ∧ 2 ≤ k ∧ ∃ (Q₁ R₁ : Matrix (Fin n) (Fin n) ℤ) (K : Matrix (Fin n) (Fin n) ℚ)
        (Kinv : Matrix (Fin n) (Fin n) ℤ) (ω₁ : Fin n → ℤ), OddSevenData Q₁ R₁ ω₁ ∧
        toRat Q₁ = Kᵀ * toRat Q * K ∧ K * toRat Kinv = 1 ∧ Q₁.det = 49 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro Q R ω h hdet
  have hc := h.det_cases hn
  match k, ih, hdet with
  | 0, _, hdet => exact absurd (by rw [hdet]; rfl) hc.2.1
  | 1, _, hdet => exact absurd (by rw [hdet]; rfl) hc.2.2
  | 2, _, hdet =>
    exact ⟨⟨1, rfl⟩, le_refl 2, Q, R, 1, 1, ω, h,
      by rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one],
      by rw [toRat_one, Matrix.one_mul], by rw [hdet]; norm_num⟩
  | k + 3, ih, hdet =>
    have h343 : 343 ≤ Q.det := by
      rw [hdet, pow_add]
      have : (1 : ℤ) ≤ 7 ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    obtain ⟨y, hy, j, hj⟩ := form_isotropic_vector h.form h343
    obtain ⟨Q₁, R₁, K, Kinv, h₁, hQ₁, hK, hd⟩ := h.step y hy j hj
    have hd₁ : Q₁.det = 7 ^ (k + 1) := by
      have h3 : (49 : ℤ) * Q₁.det = 49 * 7 ^ (k + 1) := by
        rw [← hd, hdet]
        ring
      linarith
    obtain ⟨he, -, Q₂, R₂, K₂, Kinv₂, ω₂, h₂, hQ₂, hK₂, hdet₂⟩ := ih (k + 1) (by omega) h₁ hd₁
    refine ⟨?_, by omega, Q₂, R₂, K * K₂, Kinv₂ * Kinv, ω₂, h₂, ?_, ?_, hdet₂⟩
    · obtain ⟨r, hr⟩ := he
      exact ⟨r + 1, by omega⟩
    · rw [hQ₂, hQ₁, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    · rw [toRat_mul, Matrix.mul_assoc, ← Matrix.mul_assoc K₂, hK₂, Matrix.one_mul, hK]

theorem OddSevenData.det_pow (hn : n % 8 = 6) {Q R : Matrix (Fin n) (Fin n) ℤ} {ω : Fin n → ℤ}
    (h : OddSevenData Q R ω) : ∃ k, Q.det = 7 ^ k := by
  have h2 : Q.det.natAbs ∣ 7 ^ n := by
    have := Int.natAbs_dvd_natAbs.mpr (Dvd.intro _ h.form.det_mul)
    simpa using this
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_seven).mp h2
  refine ⟨k, ?_⟩
  have := Int.natAbs_of_nonneg (h.det_cases hn).1.le
  rw [← this, hk]
  push_cast
  rfl

theorem OddSevenData.anisotropic (hn : n % 8 = 6) {Q R : Matrix (Fin n) (Fin n) ℤ}
    {ω : Fin n → ℤ} (h : OddSevenData Q R ω) (h49 : Q.det = 49) (y : Fin n → ℤ)
    (hy : (7 : ℤ) ∣ y ⬝ᵥ (R *ᵥ y)) (j : Fin n) : (7 : ℤ) ∣ (R *ᵥ y) j := by
  by_contra hj
  obtain ⟨Q₁, R₁, K, Kinv, h₁, -, -, hd⟩ := h.step y hy j hj
  have : Q₁.det = 1 := by linarith
  exact (h₁.det_cases hn).2.1 this

theorem OddSevenData.no_unimodular (hn : n % 8 = 6) {Q R : Matrix (Fin n) (Fin n) ℤ}
    {ω : Fin n → ℤ} (h : OddSevenData Q R ω) (Q₁ : Matrix (Fin n) (Fin n) ℤ)
    (K : Matrix (Fin n) (Fin n) ℚ) (Kinv : Matrix (Fin n) (Fin n) ℤ)
    (hQ₁ : toRat Q₁ = Kᵀ * toRat Q * K) (hK : K * toRat Kinv = 1) : Q₁.det.natAbs ≠ 1 := by
  intro h1
  have hKK' : toRat Kinv * K = 1 := mul_eq_one_comm.mp hK
  have hsym : Q₁ᵀ = Q₁ := by
    apply int_mat_cast_eq
    rw [toRat_transpose, hQ₁, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← toRat_transpose, h.form.symm, Matrix.mul_assoc]
  have hsq : Q₁.det * Q₁.det = 1 := by
    rcases Int.natAbs_eq Q₁.det with h2 | h2 <;> rw [h2, h1] <;> norm_num
  have hmul : Q₁ * ((7 * Q₁.det) • Q₁.adjugate) = (7 : ℤ) • 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_assoc, hsq, mul_one]
  have hpd : ∀ v : Fin n → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (Q₁ *ᵥ v) := by
    intro v hv
    have hKv : K *ᵥ ratVec v ≠ 0 := by
      intro h0
      apply hv
      have h2 : toRat Kinv *ᵥ (K *ᵥ ratVec v) = ratVec v := by
        rw [mulVec_mulVec, hKK', one_mulVec]
      rw [h0, mulVec_zero] at h2
      funext i
      have := congrFun h2 i
      simp [ratVec] at this
      exact_mod_cast this.symm
    have h2 := pd_rat h.form.pd _ hKv
    have h3 : ((v ⬝ᵥ (Q₁ *ᵥ v) : ℤ) : ℚ) = (K *ᵥ ratVec v) ⬝ᵥ (toRat Q *ᵥ (K *ᵥ ratVec v)) := by
      rw [quad_toRat, hQ₁, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
        Matrix.transpose_transpose]
    have h4 : (0 : ℚ) < ((v ⬝ᵥ (Q₁ *ᵥ v) : ℤ) : ℚ) := by rw [h3]; exact h2
    exact_mod_cast h4
  have h₁ : SevenForm Q₁ ((7 * Q₁.det) • Q₁.adjugate) := ⟨hsym, hpd, hmul⟩
  have hK₇ : toRat (R * Kinvᵀ * Q₁) = (7 : ℚ) • K := by
    have hRQ : toRat R * toRat Q = (7 : ℚ) • 1 := by
      rw [← toRat_mul, h.form.R_mul]
      ext i j
      simp only [toRat, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [toRat_mul, toRat_mul, toRat_transpose, hQ₁]
    calc toRat R * (toRat Kinv)ᵀ * (Kᵀ * toRat Q * K)
        = toRat R * (K * toRat Kinv)ᵀ * toRat Q * K := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (7 : ℚ) • K := by
          rw [hK, Matrix.transpose_one, Matrix.mul_one, hRQ, Matrix.smul_mul, Matrix.one_mul]
  have h₂ := h.transfer h₁ hQ₁ hK hK₇
  have hc := h₂.det_cases hn
  have : Q₁.det = 1 := by
    rcases Int.natAbs_eq Q₁.det with h2 | h2
    · rw [h2, h1]; rfl
    · rw [h1] at h2; omega
  exact hc.2.1 this

end Conway99
