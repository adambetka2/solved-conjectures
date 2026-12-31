module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open Polynomial Matrix

namespace HigherMetrics

def quadPoly : ℚ[X] := X * (X + 1)

lemma quadPoly_monic : quadPoly.Monic := by
  unfold quadPoly
  exact monic_X.mul (monic_X_add_C 1)

lemma quadPoly_natDegree : quadPoly.natDegree = 2 := by
  unfold quadPoly
  rw [show (1 : ℚ[X]) = C 1 from rfl, natDegree_mul X_ne_zero (X_add_C_ne_zero 1),
    natDegree_X, natDegree_X_add_C]

lemma quadPoly_pow_monic (N : ℕ) : (quadPoly ^ N).Monic :=
  quadPoly_monic.pow N

lemma quadPoly_pow_natDegree (N : ℕ) : (quadPoly ^ N).natDegree = 2 * N := by
  rw [quadPoly_monic.natDegree_pow, quadPoly_natDegree]
  ring

lemma quadPoly_comp_neg_sub_one : quadPoly.comp (-X - 1) = quadPoly := by
  unfold quadPoly
  simp only [mul_comp, add_comp, X_comp, one_comp]
  ring

lemma quadPoly_pow_comp_neg_sub_one (N : ℕ) : (quadPoly ^ N).comp (-X - 1) = quadPoly ^ N := by
  rw [pow_comp, quadPoly_comp_neg_sub_one]

lemma quadPoly_pow_coeff (N d : ℕ) :
    (quadPoly ^ N).coeff d =
      if N ≤ d ∧ d ≤ 2 * N then (Nat.choose N (2 * N - d) : ℚ) else 0 := by
  have hq : quadPoly ^ N = X ^ N * (X + 1) ^ N := by
    unfold quadPoly
    rw [mul_pow]
  rw [hq, coeff_X_pow_mul']
  by_cases hN : N ≤ d
  · simp only [hN, ↓reduceIte, true_and]
    rw [coeff_X_add_one_pow ℚ N (d - N)]
    by_cases h2 : d ≤ 2 * N
    · simp only [h2, ↓reduceIte]
      have hsym : N - (d - N) = 2 * N - d := by omega
      rw [← Nat.choose_symm (by omega : d - N ≤ N), hsym]
    · simp only [h2, ↓reduceIte]
      rw [Nat.choose_eq_zero_of_lt (by omega : N < d - N)]
      simp
  · simp [hN]

private lemma derivative_comp_neg_sub_one (P : ℚ[X]) :
    derivative (P.comp (-X - 1)) = -(derivative P).comp (-X - 1) := by
  rw [derivative_comp]
  have hd : derivative (-X - 1 : ℚ[X]) = -1 := by
    simp [derivative_sub, derivative_neg, derivative_X, derivative_one]
  rw [hd]
  ring

private lemma iterate_derivative_comp_neg_sub_one (L : ℕ) (P : ℚ[X]) :
    (derivative^[L] P).comp (-X - 1) = (-1 : ℚ[X]) ^ L * derivative^[L] (P.comp (-X - 1)) := by
  induction L generalizing P with
  | zero => simp
  | succ L ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (derivative P),
      derivative_comp_neg_sub_one]
    have hneg : ∀ (k : ℕ) (Q : ℚ[X]), derivative^[k] (-Q) = -(derivative^[k] Q) := by
      intro k
      induction k with
      | zero => intro Q; rfl
      | succ k ihk =>
        intro Q
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk Q, map_neg]
    rw [hneg L, pow_succ]
    ring

private lemma coeff_iterate_derivative_eq (L : ℕ) (P : ℚ[X]) (t : ℕ) :
    (derivative^[L] P).coeff t = (Nat.descFactorial (t + L) L : ℚ) * P.coeff (t + L) := by
  induction L generalizing t with
  | zero => simp
  | succ L ih =>
    rw [Function.iterate_succ_apply', coeff_derivative, ih (t + 1)]
    have hadd : t + 1 + L = t + (L + 1) := by omega
    rw [hadd, show Nat.descFactorial (t + (L + 1)) (L + 1) =
        Nat.descFactorial (t + (L + 1)) L * (t + 1) by
      rw [Nat.descFactorial_succ]
      have : t + (L + 1) - L = t + 1 := by omega
      rw [this, mul_comm]]
    push_cast
    ring

private lemma iterate_derivative_natDegree_le (L : ℕ) (P : ℚ[X]) :
    (derivative^[L] P).natDegree ≤ P.natDegree - L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Function.iterate_succ_apply']
    have h1 := natDegree_derivative_le (derivative^[L] P)
    omega

private lemma coeff_eq_zero_of_iterate_derivative_eq_zero {L : ℕ} {P : ℚ[X]}
    (h : derivative^[L] P = 0) {d : ℕ} (hd : L ≤ d) : P.coeff d = 0 := by
  have he := congrArg (fun Q : ℚ[X] => Q.coeff (d - L)) h
  rw [coeff_zero, coeff_iterate_derivative_eq, Nat.sub_add_cancel hd] at he
  have hpos : 0 < Nat.descFactorial d L := Nat.descFactorial_pos.mpr hd
  have hne : (Nat.descFactorial d L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  exact (mul_eq_zero.mp he).resolve_left hne

def elimMat (m k : ℕ) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.of fun r i => (quadPoly ^ (m + 1 - k + i.1)).coeff (2 * m + 1 - 2 * k + r.1)

def elimRhs (m k : ℕ) : Fin k → ℚ :=
  fun i => (quadPoly ^ (m + 1 - k + i.1)).coeff (2 * m + 1 - k)

theorem elimMat_mulVec_inj {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    {α : Fin k → ℚ} (hα : (elimMat m k) *ᵥ α = 0) : α = 0 := by
  let P : ℚ[X] := ∑ i : Fin k, C (α i) * quadPoly ^ (m + 1 - k + i.1)
  have hP_coeff (d : ℕ) : P.coeff d = ∑ i : Fin k, α i * (quadPoly ^ (m + 1 - k + i.1)).coeff d := by
    change (Polynomial.lcoeff ℚ d) P = _
    simp [P, map_sum, coeff_C_mul]
  have hP_sym : P.comp (-X - 1) = P := by
    simp only [P, sum_comp, mul_comp, C_comp, quadPoly_pow_comp_neg_sub_one]
  have hP_deg : P.natDegree ≤ 2 * m := by
    refine natDegree_sum_le_of_forall_le Finset.univ _ fun i _ => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [quadPoly_pow_natDegree]
    omega
  let L : ℕ := 2 * m + 1 - 2 * k
  let Q : ℚ[X] := derivative^[L] P
  have hQ_zero_low (t : ℕ) (ht : t < k) : Q.coeff t = 0 := by
    change (derivative^[L] P).coeff t = 0
    rw [coeff_iterate_derivative_eq, hP_coeff]
    have hrow := congrFun hα ⟨t, ht⟩
    simp only [Matrix.mulVec, dotProduct, elimMat, Matrix.of_apply, Pi.zero_apply] at hrow
    have hidx : t + L = 2 * m + 1 - 2 * k + t := by omega
    rw [hidx]
    have hsum : (∑ i : Fin k, α i * (quadPoly ^ (m + 1 - k + i.1)).coeff (2 * m + 1 - 2 * k + t)) = 0 := by
      convert hrow using 1
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hsum, mul_zero]
  have hXk_dvd : X ^ k ∣ Q := X_pow_dvd_iff.mpr hQ_zero_low
  have hQ_sym : Q.comp (-X - 1) = (-1 : ℚ[X]) ^ L * Q := by
    change (derivative^[L] P).comp (-X - 1) = _
    rw [iterate_derivative_comp_neg_sub_one, hP_sym]
  have hX1k_dvd : (X + 1) ^ k ∣ Q := by
    obtain ⟨R, hR⟩ := hXk_dvd
    have hc := congrArg (fun S : ℚ[X] => S.comp (-X - 1)) hR
    rw [hQ_sym, mul_comp, pow_comp, X_comp] at hc
    have hneg : (-X - 1 : ℚ[X]) ^ k = (-1 : ℚ[X]) ^ k * (X + 1) ^ k := by
      rw [show (-X - 1 : ℚ[X]) = -(X + 1) by ring, neg_pow]
    rw [hneg] at hc
    refine ⟨(-1 : ℚ[X]) ^ L * ((-1 : ℚ[X]) ^ k * R.comp (-X - 1)), ?_⟩
    have hinv : (-1 : ℚ[X]) ^ L * ((-1 : ℚ[X]) ^ L * Q) = Q := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    rw [← hinv, hc]
    ring
  have hcop : IsCoprime (X ^ k : ℚ[X]) ((X + 1) ^ k) := by
    refine IsCoprime.pow ?_
    exact ⟨-1, 1, by ring⟩
  have hprod_dvd : X ^ k * (X + 1) ^ k ∣ Q := hcop.mul_dvd hXk_dvd hX1k_dvd
  have hQ_eq_zero : Q = 0 := by
    by_contra hne
    have hdeg_le : Q.natDegree ≤ 2 * k - 1 := by
      have h1 : Q.natDegree ≤ P.natDegree - L := iterate_derivative_natDegree_le L P
      omega
    have hdeg_prod : (X ^ k * (X + 1) ^ k : ℚ[X]).natDegree = 2 * k := by
      rw [← mul_pow]
      exact quadPoly_pow_natDegree k
    have hle := natDegree_le_of_dvd hprod_dvd hne
    omega
  have hP_zero_hi (d : ℕ) (hd : L ≤ d) : P.coeff d = 0 :=
    coeff_eq_zero_of_iterate_derivative_eq_zero hQ_eq_zero hd
  have hP_dvd : quadPoly ^ (m + 1 - k) ∣ P := by
    refine Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right ?_ _
    exact pow_dvd_pow quadPoly (by omega)
  have hP_eq_zero : P = 0 := by
    by_contra hne
    have hlt : P.natDegree < L := by
      by_contra hge
      exact leadingCoeff_ne_zero.mpr hne (hP_zero_hi P.natDegree (by omega))
    have hle := natDegree_le_of_dvd hP_dvd hne
    rw [quadPoly_pow_natDegree] at hle
    omega
  suffices hzero : ∀ s : ℕ, s ≤ k → ∀ i : Fin k, k - s ≤ i.1 → α i = 0 by
    funext i
    exact hzero k le_rfl i (by omega)
  intro s
  induction s with
  | zero =>
    intro _ i hi
    omega
  | succ s ih =>
    intro hs i hi
    by_cases hgt : k - s ≤ i.1
    · exact ih (by omega) i hgt
    · have hi_eq : i.1 = k - (s + 1) := by omega
      have hc := hP_coeff (2 * (m + 1 - k + i.1))
      rw [hP_eq_zero, coeff_zero] at hc
      have hsingle : (∑ j : Fin k, α j * (quadPoly ^ (m + 1 - k + j.1)).coeff (2 * (m + 1 - k + i.1))) =
          α i * 1 := by
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
        · have hlead : (quadPoly ^ (m + 1 - k + i.1)).coeff (2 * (m + 1 - k + i.1)) = 1 := by
            rw [← quadPoly_pow_natDegree]
            exact (quadPoly_pow_monic _).leadingCoeff
          rw [hlead]
        · intro j _ hji
          by_cases hlt : j.1 < i.1
          · have hdeg_lt : (quadPoly ^ (m + 1 - k + j.1)).natDegree < 2 * (m + 1 - k + i.1) := by
              rw [quadPoly_pow_natDegree]; omega
            rw [coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
          · have hj_ge : k - s ≤ j.1 := by
              have hne : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
              omega
            rw [ih (by omega) j hj_ge, zero_mul]
      rw [hsingle, mul_one] at hc
      exact hc.symm

theorem elimMat_det_ne_zero {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (elimMat m k).det ≠ 0 := by
  intro hdet
  obtain ⟨α, hα_ne, hα_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hα_ne (elimMat_mulVec_inj hk1 hkm hα_zero)

def elimCoeff (m k : ℕ) : Fin k → ℚ :=
  (elimMat m k)ᵀ⁻¹ *ᵥ elimRhs m k

theorem elimCoeff_spec {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (j : ℕ) (_hj1 : 1 ≤ j) (hjm : j ≤ m) :
    ∑ r : Fin k, elimCoeff m k r *
        (quadPoly ^ j).coeff (2 * m + 1 - 2 * k + r.1) =
      (quadPoly ^ j).coeff (2 * m + 1 - k) := by
  by_cases hj : m + 1 - k ≤ j
  · let i : Fin k := ⟨j - (m + 1 - k), by omega⟩
    have hi_eq : m + 1 - k + i.1 = j := by dsimp only [i]; omega
    have hdetT : (elimMat m k)ᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose]; exact elimMat_det_ne_zero hk1 hkm
    have hmul : (elimMat m k)ᵀ *ᵥ elimCoeff m k = elimRhs m k := by
      unfold elimCoeff
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetT),
        Matrix.one_mulVec]
    have hi := congrFun hmul i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, elimMat, elimRhs,
      Matrix.of_apply, hi_eq] at hi
    convert hi using 1
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  · have hdeg_lt (d : ℕ) (hd : 2 * m + 1 - 2 * k ≤ d) : (quadPoly ^ j).coeff d = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      rw [quadPoly_pow_natDegree]
      omega
    rw [hdeg_lt (2 * m + 1 - k) (by omega)]
    exact Finset.sum_eq_zero fun r _ => by rw [hdeg_lt _ (by omega), mul_zero]

theorem elimCoeff_binom {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    ∑ r : Fin k, elimCoeff m k r *
        (if j ≤ 2 * m + 1 - 2 * k + r.1 ∧ 2 * m + 1 - 2 * k + r.1 ≤ 2 * j
         then (Nat.choose j (2 * j - (2 * m + 1 - 2 * k + r.1)) : ℚ) else 0) =
      if j ≤ 2 * m + 1 - k ∧ 2 * m + 1 - k ≤ 2 * j
      then (Nat.choose j (2 * j - (2 * m + 1 - k)) : ℚ) else 0 := by
  have h := elimCoeff_spec hk1 hkm j hj1 hjm
  simp_rw [quadPoly_pow_coeff] at h
  exact h

end HigherMetrics
end
