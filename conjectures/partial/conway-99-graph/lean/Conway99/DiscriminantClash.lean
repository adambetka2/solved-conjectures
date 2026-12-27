module

public import Conway99.KernelBasis
public import Conway99.EisensteinRing
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Matrix
open scoped ComplexOrder

section Compare

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem gram_det_compare {r s : ℕ} (S : Matrix ι ι F) (B₁ : Matrix ι (Fin r) F)
    (Y₁ C₁ : Matrix (Fin r) ι F) (B₂ : Matrix ι (Fin s) F) (Y₂ C₂ : Matrix (Fin s) ι F)
    (h₁ : S = B₁ * Y₁) (h₁' : S * B₁ = B₁) (h₁'' : C₁ * B₁ = 1)
    (h₂ : S = B₂ * Y₂) (h₂' : S * B₂ = B₂) (h₂'' : C₂ * B₂ = 1) :
    ∃ u : F, u ≠ 0 ∧ (B₁ᵀ * B₁).det = u * u * (B₂ᵀ * B₂).det := by
  have e₁ : B₁ = B₂ * (Y₂ * B₁) := by rw [← Matrix.mul_assoc, ← h₂, h₁']
  have e₂ : B₂ = B₁ * (Y₁ * B₂) := by rw [← Matrix.mul_assoc, ← h₁, h₂']
  set U := Y₂ * B₁
  set W := Y₁ * B₂
  have hWU : W * U = 1 := by
    calc W * U = C₁ * (B₁ * W) * U := by rw [← Matrix.mul_assoc C₁ B₁, h₁'', Matrix.one_mul]
      _ = 1 := by rw [← e₂, Matrix.mul_assoc, ← e₁, h₁'']
  have hUW : U * W = 1 := by
    calc U * W = C₂ * (B₂ * U) * W := by rw [← Matrix.mul_assoc C₂ B₂, h₂'', Matrix.one_mul]
      _ = 1 := by rw [← e₁, Matrix.mul_assoc, ← e₂, h₂'']
  have hrs : r = s := by
    have h := LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap U.mulVecLin W.mulVecLin
      (by rw [← Matrix.mulVecLin_mul, hUW, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, hWU, Matrix.mulVecLin_one]))
    simpa using h
  subst hrs
  refine ⟨U.det, ?_, ?_⟩
  · intro h
    have h1 := congrArg Matrix.det hUW
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  · conv_lhs => rw [e₁]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B₂ᵀ, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_transpose]
    ring

end Compare

theorem valuation_clash (d g e k : ℤ) (r : ℕ) (hd : 0 ≤ d) (hk : k * d = 231 ^ r)
    (hd3 : (d : ZMod 3) = 1) (hg : ¬ (11 : ℤ) ∣ g) (h : 297 * d = e * e * g) : False := by
  lift d to ℕ using hd
  have hdvd : d ∣ 231 ^ r := by
    have : (d : ℤ) ∣ ((231 ^ r : ℕ) : ℤ) := ⟨k, by push_cast; rw [← hk]; ring⟩
    exact_mod_cast this
  have h3 : d % 3 = 1 := by
    have h1 : ((d : ℕ) : ZMod 3) = ((1 : ℕ) : ZMod 3) := by simpa using hd3
    exact (ZMod.natCast_eq_natCast_iff' d 1 3).mp h1
  have hcop : Nat.Coprime d (3 ^ r) := by
    apply Nat.Coprime.pow_right
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)).symm
  have hdvd2 : d ∣ 7 ^ r * 11 ^ r := by
    have h1 : 231 ^ r = 3 ^ r * (7 ^ r * 11 ^ r) := by
      rw [← mul_pow, ← mul_pow]
      norm_num
    rw [h1] at hdvd
    exact hcop.dvd_of_dvd_mul_left hdvd
  obtain ⟨x, y, hx, hy, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd2
  obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hx
  obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp hy
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hg0 : g ≠ 0 := fun h0 => hg (h0 ▸ dvd_zero _)
  have he0 : e ≠ 0 := by
    rintro rfl
    have h1 : (0 : ℤ) < 297 * ((7 ^ a * 11 ^ b : ℕ) : ℤ) := by positivity
    rw [h] at h1
    simp at h1
  have hv := congrArg (padicValInt 11) h
  rw [padicValInt.mul (mul_ne_zero he0 he0) hg0, padicValInt.mul he0 he0,
    padicValInt.eq_zero_of_not_dvd hg] at hv
  have hl : padicValInt 11 (297 * ((7 ^ a * 11 ^ b : ℕ) : ℤ)) = 1 + b := by
    have h1 : 297 * ((7 ^ a * 11 ^ b : ℕ) : ℤ) = ((11 ^ (1 + b) * (27 * 7 ^ a) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [h1, padicValInt.of_nat, Nat.multiplicity_mul (by positivity) (by positivity),
      Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd, add_zero]
    intro h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h2 with h2 | h2
    · norm_num at h2
    · have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h2)
      norm_num at this
  rw [hl] at hv
  have h7 : 7 ^ a % 3 = 1 := by
    rw [Nat.pow_mod]
    simp
  have h11 : 11 ^ b % 3 = 2 := by
    obtain ⟨t, ht⟩ : ∃ t, b = 2 * t + 1 := ⟨padicValInt 11 e - 1, by omega⟩
    rw [ht, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    simp
  rw [Nat.mul_mod, h7, h11] at h3
  omega

theorem eisenstein_gram_mod {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (B : Matrix ι (Fin r) Eis) (K : Matrix (Fin r) (Fin r) Eis)
    (hK : K * (Bᴴ * B) = (7 : Eis) • (1 : Matrix _ _ Eis)) :
    ((B.map Eis.toThree)ᵀ * B.map Eis.toThree).det = 1 := by
  obtain ⟨d, hd, hdet⟩ := Eis.exists_int_of_gram B
  have h1 := congrArg Matrix.det hK
  rw [Matrix.det_mul, hdet, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at h1
  have h2 := congrArg Eis.size h1
  have hpow : ∀ n : ℕ, Eis.size ((7 : Eis) ^ n) = 49 ^ n := by
    intro n
    induction n with
    | zero => simp [Eis.size, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    | succ n ih =>
      rw [pow_succ, Eis.size_mul, ih, pow_succ]
      congr 1
  have hsz : Eis.size (d : Eis) = d ^ 2 := by simp [Eis.size]; ring
  rw [Eis.size_mul, hpow, hsz] at h2
  have h3 : d ^ 2 ∣ (7 ^ r) ^ 2 := ⟨Eis.size K.det, by
    rw [← pow_mul, mul_comm r 2, pow_mul, mul_comm (d ^ 2), h2]
    norm_num⟩
  have h4 : d ∣ 7 ^ r := (Int.pow_dvd_pow_iff two_ne_zero).mp h3
  lift d to ℕ using hd
  have h5 : d ∣ 7 ^ r := by exact_mod_cast h4
  obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow (by norm_num)).mp h5
  have h6 : (B.map Eis.toThree)ᵀ * B.map Eis.toThree = (Bᴴ * B).map Eis.toThree := by
    rw [Matrix.map_mul]
    congr 1
    ext i j
    simp [Matrix.conjTranspose_apply, Eis.toThree_star]
  rw [h6, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_intCast]
  push_cast
  rw [show (7 : ZMod 3) = 1 from rfl, one_pow]

theorem mul_self_eq_one_of_ne_zero_three : ∀ x : ZMod 3, x ≠ 0 → x * x = 1 := by decide

section Orbits

variable {α γ : Type*} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]

def orbitWeight (α γ : Type*) [DecidableEq α] [DecidableEq γ] :
    Matrix (α ⊕ γ) (α ⊕ γ) ℤ := Matrix.diagonal (Sum.elim (fun _ => 1) fun _ => 3)

def orbitCoweight (α γ : Type*) [DecidableEq α] [DecidableEq γ] :
    Matrix (α ⊕ γ) (α ⊕ γ) ℤ := Matrix.diagonal (Sum.elim (fun _ => 3) fun _ => 1)

def orbitSizes (α γ : Type*) : α ⊕ γ → ℤ := Sum.elim (fun _ => 3) fun _ => 1

def orbitOnes (α γ : Type*) : Matrix (α ⊕ γ) (α ⊕ γ) ℤ := Matrix.of fun i _ => orbitSizes α γ i

theorem orbitCoweight_mul : orbitCoweight α γ * orbitWeight α γ = (3 : ℤ) • 1 := by
  rw [orbitCoweight, orbitWeight, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one,
    ← Matrix.diagonal_smul]
  congr 1
  ext i
  rcases i with i | i <;> simp

theorem gram_det_nonneg {r : ℕ} (B : Matrix (α ⊕ γ) (Fin r) ℤ) :
    0 ≤ (Bᵀ * orbitWeight α γ * B).det := by
  have hW : ((orbitWeight α γ).map (Int.castRingHom ℂ)).PosSemidef := by
    rw [orbitWeight, Matrix.diagonal_map (map_zero _), Matrix.posSemidef_diagonal_iff]
    rintro (i | i) <;> simp
  have h1 := (hW.conjTranspose_mul_mul_same (B.map (Int.castRingHom ℂ))).det_nonneg
  have h2 : (B.map (Int.castRingHom ℂ))ᴴ * (orbitWeight α γ).map (Int.castRingHom ℂ) *
      B.map (Int.castRingHom ℂ) =
      (Int.castRingHom ℂ).mapMatrix (Bᵀ * orbitWeight α γ * B) := by
    rw [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul]
    congr 2
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [h2, ← RingHom.map_det, eq_intCast] at h1
  exact_mod_cast h1

theorem orbit_clash [Nonempty α] (Q : Matrix (α ⊕ γ) (α ⊕ γ) ℤ) (M : Matrix α α Eis)
    (hcard : 3 * Fintype.card α + Fintype.card γ = 99)
    (hsymm : Qᵀ * orbitWeight α γ = orbitWeight α γ * Q)
    (hQ : Q * Q = (12 : ℤ) • 1 + (2 : ℤ) • orbitOnes α γ - Q)
    (hQJ : Q * orbitOnes α γ = (14 : ℤ) • orbitOnes α γ)
    (hM : Mᴴ = M) (hMM : M * M = (12 : Eis) • 1 - M)
    (hmod : ∀ a b, Eis.toThree (M a b) = (Q (Sum.inl a) (Sum.inl b) : ZMod 3))
    (hclique : ∀ f g, Q (Sum.inr f) (Sum.inr g) = if f = g then 0 else 1) : False := by
  set J := orbitOnes α γ with hJ
  set D := orbitWeight α γ with hD
  have hsum : ∑ i, orbitSizes α γ i = 99 := by
    rw [Fintype.sum_sum_type]
    simp only [orbitSizes, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have : (3 * Fintype.card α + Fintype.card γ : ℤ) = 99 := by exact_mod_cast hcard
    linarith
  have hJJ : J * J = (99 : ℤ) • J := by
    ext i j
    simp only [hJ, orbitOnes, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, hsum, mul_comm]
  have hJQ : J * Q = (14 : ℤ) • J := by
    have h1 : (2 : ℤ) • J = Q * Q - (12 : ℤ) • 1 + Q := by rw [hQ]; abel
    have h2 : (2 : ℤ) • (J * Q) = (2 : ℤ) • (Q * J) := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, h1]
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    rw [hQJ] at h2
    exact smul_right_injective _ (two_ne_zero) h2
  have hDJ : Jᵀ * D = D * J := by
    ext i j
    rw [hD, orbitWeight, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases i with i | i <;> rcases j with j | j <;> simp [hJ, orbitOnes, orbitSizes]
  set N : Matrix (α ⊕ γ) (α ⊕ γ) ℤ := (11 : ℤ) • Q + (44 : ℤ) • 1 - (2 : ℤ) • J with hN
  set P : Matrix (α ⊕ γ) (α ⊕ γ) ℤ := (9 : ℤ) • Q + (36 : ℤ) • 1 - J with hP
  have hNN : N * N = (77 : ℤ) • N := by
    simp only [hN, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hQ, hQJ, hJQ, hJJ]
    module
  have hPP : P * P = (63 : ℤ) • P := by
    simp only [hP, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hQ, hQJ, hJQ, hJJ]
    module
  have hPN : P * N = (63 : ℤ) • N := by
    simp only [hN, hP, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hQ, hQJ, hJQ, hJJ]
    module
  have hJN : J * N = 0 := by
    simp only [hN, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hJQ, hJJ]
    module
  have hND : Nᴴ * D = D * N := by
    simp only [hN, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.sub_mul,
      Matrix.add_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hsymm, hDJ]
  have hPD : Pᴴ * D = D * P := by
    simp only [hP, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.sub_mul,
      Matrix.add_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hsymm, hDJ]
  obtain ⟨r, B, X, C, hCB, hNX, hXB, hNB, htr, -⟩ := exists_kernel_basis N 77 hNN
  obtain ⟨t, W, X', C', hCW, hPX, hXW, hPW, htr', hspan⟩ := exists_kernel_basis P 63 hPP
  have htrJ : J.trace = 99 := by
    rw [← hsum]
    rfl
  have ht : t = 1 + r := by
    rw [hN, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, htrJ] at htr
    rw [hP, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      htrJ] at htr'
    simp only [smul_eq_mul] at htr htr'
    have : (t : ℤ) = 1 + r := by linarith
    exact_mod_cast this
  subst ht
  obtain ⟨K, hK⟩ := exists_gram_cofactor N D (orbitCoweight α γ) 77 3 hND orbitCoweight_mul
    B X C hCB hNX hXB
  obtain ⟨K', hK'⟩ := exists_gram_cofactor P D (orbitCoweight α γ) 63 3 hPD orbitCoweight_mul
    W X' C' hCW hPX hXW
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hK hK'
  let U : Matrix (α ⊕ γ) (Fin 1) ℤ := Matrix.of fun i _ => orbitSizes α γ i
  obtain ⟨a₀⟩ := (inferInstance : Nonempty α)
  have hcol : ∀ (A : Matrix (α ⊕ γ) (α ⊕ γ) ℤ), A * U = (A * J).submatrix id fun _ => Sum.inl a₀ := by
    intro A
    ext i j
    simp [Matrix.mul_apply, U, hJ, orbitOnes]
  have hPU : P * U = (63 : ℤ) • U := by
    rw [hcol]
    have h1 : P * J = (63 : ℤ) • J := by
      simp only [hP, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, hQJ, hJJ]
      module
    rw [h1]
    rfl
  have hJB : J * B = 0 := by
    have h1 : (77 : ℤ) • (J * B) = 0 := by
      rw [← Matrix.mul_smul, ← hNB, ← Matrix.mul_assoc, hJN, Matrix.zero_mul]
    exact (smul_eq_zero.mp h1).resolve_left (by norm_num)
  have hPB : P * B = (63 : ℤ) • B := by
    have h1 : (77 : ℤ) • (P * B) = (77 : ℤ) • ((63 : ℤ) • B) := by
      rw [← Matrix.mul_smul, ← hNB, ← Matrix.mul_assoc, hPN, Matrix.smul_mul, hNB, smul_comm]
    exact smul_right_injective _ (by norm_num) h1
  have hUB : Uᵀ * D * B = 0 := by
    ext i j
    have h2 := congrFun (congrFun hJB (Sum.inl a₀)) j
    simp only [Matrix.mul_apply, hJ, orbitOnes, Matrix.of_apply, ← Finset.mul_sum,
      Matrix.zero_apply] at h2
    have h3 : ∀ x, (Uᵀ * D) i x = 3 := by
      intro x
      rw [hD, orbitWeight, Matrix.mul_diagonal]
      rcases x with x | x <;> simp [U, orbitSizes]
    simp only [Matrix.mul_apply (M := Uᵀ * D), h3, ← Finset.mul_sum, Matrix.zero_apply]
    simpa [orbitSizes] using h2
  have hUU : Uᵀ * D * U = (297 : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
    ext i j
    have h3 : ∀ x, (Uᵀ * D) i x = 3 := by
      intro x
      rw [hD, orbitWeight, Matrix.mul_diagonal]
      rcases x with x | x <;> simp [U, orbitSizes]
    simp only [Matrix.mul_apply (M := Uᵀ * D), h3, ← Finset.mul_sum]
    simp only [U, Matrix.of_apply, hsum, Matrix.smul_apply, Subsingleton.elim i j,
      Matrix.one_apply_eq]
    norm_num
  let e : Fin (1 + r) ≃ Fin 1 ⊕ Fin r := finSumFinEquiv.symm
  let Y : Matrix (α ⊕ γ) (Fin (1 + r)) ℤ := (Matrix.fromCols U B).submatrix id e
  have hPY : P * Y = (63 : ℤ) • Y := by
    have h1 : P * Matrix.fromCols U B = (63 : ℤ) • Matrix.fromCols U B := by
      rw [Matrix.mul_fromCols, hPU, hPB]
      ext i j
      rcases j with j | j <;> simp
    have h2 : P * Y = (P * Matrix.fromCols U B).submatrix id e := rfl
    rw [h2, h1]
    rfl
  have hWY := hspan Y hPY
  have hdetY : (Yᵀ * D * Y).det = 297 * (Bᵀ * D * B).det := by
    have hBU : Bᵀ * D * U = 0 := by
      have h1 := congrArg Matrix.transpose hUB
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hD,
        orbitWeight, Matrix.diagonal_transpose, Matrix.transpose_zero, ← Matrix.mul_assoc] at h1
      exact h1
    have h1 : Yᵀ * D * Y = (Matrix.fromBlocks (Uᵀ * D * U) 0 0 (Bᵀ * D * B)).submatrix e e := by
      have h2 : (Matrix.fromCols U B)ᵀ * D * Matrix.fromCols U B =
          Matrix.fromBlocks (Uᵀ * D * U) 0 0 (Bᵀ * D * B) := by
        rw [Matrix.transpose_fromCols, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols, hUB, hBU]
      rw [← h2]
      rfl
    rw [h1, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, hUU,
      Matrix.det_smul, Matrix.det_one, Fintype.card_fin, pow_one, mul_one]
  have hdetW : (Yᵀ * D * Y).det = (C' * Y).det * (C' * Y).det * (Wᵀ * D * W).det := by
    have h1 : Yᵀ * D * Y = (C' * Y)ᵀ * (Wᵀ * D * W) * (C' * Y) := by
      conv_lhs => rw [← hWY]
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have hkd : K.det * (Bᵀ * D * B).det = 231 ^ r := by
    rw [← Matrix.det_mul, hK, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    norm_num
  have hg : ¬ (11 : ℤ) ∣ (Wᵀ * D * W).det := by
    intro h
    have h1 : K'.det * (Wᵀ * D * W).det = 189 ^ (1 + r) := by
      rw [← Matrix.det_mul, hK', Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
      norm_num
    have h2 : (11 : ℤ) ∣ 189 ^ (1 + r) := h1 ▸ Dvd.dvd.mul_left h _
    have h3 := (Int.prime_iff_natAbs_prime.mpr (by norm_num : Nat.Prime (11 : ℤ).natAbs)).dvd_of_dvd_pow h2
    norm_num at h3
  refine valuation_clash _ _ _ _ r (gram_det_nonneg B) hkd ?_ hg (hdetY.symm.trans hdetW)
  set N' : Matrix α α Eis := M + (4 : Eis) • 1 with hN'
  have hNN' : N' * N' = (7 : Eis) • N' := by
    simp only [hN', Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hMM]
    module
  have hNH : N'ᴴ * 1 = 1 * N' := by
    rw [Matrix.mul_one, Matrix.one_mul, hN', Matrix.conjTranspose_add, hM,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    congr 2
  obtain ⟨s, B', Z, C'', hCB', hNX', hXB', hNB', -, -⟩ := exists_kernel_basis N' 7 hNN'
  obtain ⟨L, hL⟩ := exists_gram_cofactor N' 1 1 7 1 hNH (by simp) B' Z C'' hCB' hNX' hXB'
  rw [Matrix.mul_one, one_mul] at hL
  have hone := eisenstein_gram_mod B' L hL
  let φ := Int.castRingHom (ZMod 3)
  have h3 : (3 : ZMod 3) = 0 := rfl
  let S : Matrix α α (ZMod 3) := N'.map Eis.toThree
  have hS : ∀ a b, S a b = (Q (Sum.inl a) (Sum.inl b) : ZMod 3) + (1 : Matrix α α (ZMod 3)) a b := by
    intro a b
    have h4 : Eis.toThree 4 = 1 := by
      rw [map_ofNat]
      rfl
    simp only [S, hN', Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      map_add, map_mul, hmod, h4, one_mul]
    by_cases hab : a = b
    · subst hab
      simp
    · simp [hab]
  have hdiv : ∀ a g, (Q (Sum.inl a) (Sum.inr g) : ZMod 3) = 0 := by
    intro a g
    have h1 := congrFun (congrFun hsymm (Sum.inr g)) (Sum.inl a)
    rw [hD, orbitWeight, Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
    simp only [Matrix.transpose_apply, Sum.elim_inl, Sum.elim_inr, mul_one] at h1
    rw [h1]
    push_cast
    rw [h3, zero_mul]
  let V : Matrix (α ⊕ γ) α (ZMod 3) := Matrix.of fun i b => φ (N i (Sum.inl b))
  let B₁ : Matrix α (Fin r) (ZMod 3) := Matrix.of fun a j => φ (B (Sum.inl a) j)
  let X₁ : Matrix (Fin r) α (ZMod 3) := Matrix.of fun j a => φ (X j (Sum.inl a))
  have hNl : ∀ a b, φ (N (Sum.inl a) (Sum.inl b)) = 2 * S a b := by
    intro a b
    rw [hS]
    simp only [hN, hJ, orbitOnes, orbitSizes, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, φ, eq_intCast, Sum.elim_inl]
    push_cast
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.one_apply_eq, Int.cast_one]
      linear_combination (3 * (Q (Sum.inl a) (Sum.inl a) : ZMod 3) + 12) * h3
    · simp only [Matrix.one_apply_ne hab, Matrix.one_apply_ne (Sum.inl_injective.ne hab),
        Int.cast_zero]
      linear_combination (3 * (Q (Sum.inl a) (Sum.inl b) : ZMod 3) - 2) * h3
  have hNr : ∀ i g, φ (N i (Sum.inr g)) = 0 := by
    intro i g
    rcases i with a | f
    · simp only [hN, hJ, orbitOnes, orbitSizes, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, φ, eq_intCast, Sum.elim_inl]
      push_cast
      rw [hdiv]
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, Matrix.one_apply_ne, Int.cast_zero]
      linear_combination (-2 : ZMod 3) * h3
    · simp only [hN, hJ, orbitOnes, orbitSizes, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, φ, eq_intCast, Sum.elim_inr, hclique]
      by_cases hfg : f = g
      · subst hfg
        simp only [Matrix.one_apply_eq, ↓reduceIte]
        rfl
      · simp only [Matrix.one_apply_ne (Sum.inr_injective.ne hfg), hfg, ↓reduceIte]
        rfl
  have hBV : ∀ i j, 2 * φ (B i j) = (V * B₁) i j := by
    intro i j
    have h1 := congrArg φ (congrFun (congrFun hNB i) j)
    rw [Matrix.mul_apply, Fintype.sum_sum_type, map_add, map_sum, map_sum, Matrix.smul_apply,
      smul_eq_mul, map_mul] at h1
    have h2 : ∑ x, φ (N i (Sum.inr x) * B (Sum.inr x) j) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [map_mul, hNr, zero_mul]
    rw [h2, add_zero] at h1
    have h5 : φ 77 = 2 := rfl
    rw [h5] at h1
    rw [← h1, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun x _ => map_mul _ _ _
  have h22 : (2 : ZMod 3) * 2 = 1 := rfl
  have hinv : ((2 : ZMod 3) • (C.map φ * V)) * B₁ = 1 := by
    have h1 : C.map φ * B.map φ = 1 := by
      rw [← Matrix.map_mul, hCB, Matrix.map_one _ (map_zero _) (map_one _)]
    have h2 : V * B₁ = (2 : ZMod 3) • B.map φ := by
      ext i j
      rw [← hBV]
      rfl
    rw [Matrix.smul_mul, Matrix.mul_assoc, h2, Matrix.mul_smul, h1, smul_smul, h22, one_smul]
  have hSB : S * B₁ = B₁ := by
    ext a j
    have h1 := hBV (Sum.inl a) j
    have h2 : (V * B₁) (Sum.inl a) j = 2 * (S * B₁) a j := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      change φ (N (Sum.inl a) (Sum.inl x)) * _ = _
      rw [hNl, mul_assoc]
    rw [h2] at h1
    calc (S * B₁) a j = 2 * 2 * (S * B₁) a j := by rw [h22, one_mul]
      _ = 2 * 2 * φ (B (Sum.inl a) j) := by rw [mul_assoc, ← h1, ← mul_assoc]
      _ = B₁ a j := by rw [h22, one_mul]; rfl
  have hSX : S = B₁ * ((2 : ZMod 3) • X₁) := by
    ext a b
    have h1 := congrArg φ (congrFun (congrFun hNX (Sum.inl a)) (Sum.inl b))
    rw [hNl, Matrix.mul_apply, map_sum] at h1
    have h2 : (B₁ * X₁) a b = 2 * S a b := by
      rw [h1, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun x _ =>
        (map_mul φ (B (Sum.inl a) x) (X x (Sum.inl b))).symm
    rw [Matrix.mul_smul, Matrix.smul_apply, h2, smul_eq_mul, ← mul_assoc, h22, one_mul]
  have hSX' : S = B'.map Eis.toThree * Z.map Eis.toThree := by
    rw [← Matrix.map_mul, ← hNX']
  have hSB' : S * B'.map Eis.toThree = B'.map Eis.toThree := by
    rw [← Matrix.map_mul, hNB']
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_ofNat,
      show (OfNat.ofNat 7 : ZMod 3) = 1 from rfl, one_mul]
    rfl
  have hCB'' : C''.map Eis.toThree * B'.map Eis.toThree = 1 := by
    rw [← Matrix.map_mul, hCB', Matrix.map_one _ (map_zero _) (map_one _)]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu, hdet⟩ := gram_det_compare S B₁ _ _ (B'.map Eis.toThree) _ _ hSX hSB hinv
    hSX' hSB' hCB''
  rw [hone, mul_one, mul_self_eq_one_of_ne_zero_three u hu] at hdet
  rw [← hdet]
  have hBB : B₁ᵀ * B₁ = φ.mapMatrix (Bᵀ * D * B) := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum,
      Fintype.sum_sum_type]
    have h1 : ∑ x, φ ((Bᵀ * D) i (Sum.inr x) * B (Sum.inr x) j) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hD, orbitWeight, Matrix.mul_diagonal, map_mul, map_mul, Sum.elim_inr,
        show φ 3 = 0 from rfl, mul_zero, zero_mul]
    rw [h1, add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hD, orbitWeight, Matrix.mul_diagonal, Sum.elim_inl, mul_one, map_mul]
    rfl
  rw [hBB, ← RingHom.map_det]
  rfl

end Orbits

end Conway99
