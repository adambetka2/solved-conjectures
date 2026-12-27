module

public import Conway99.Involutions

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset Matrix

section CyclicTrace

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma mul_autMatrix_apply' {G : SimpleGraph V} (σ : SimpleGraph.Aut G) (M : Matrix V V ℝ)
    (i j : V) : (M * autMatrix σ) i j = M i (σ.symm j) := by
  rw [Matrix.mul_apply]
  have hterm : ∀ k : V, M i k * autMatrix σ k j = if k = σ.symm j then M i k else 0 := by
    intro k
    by_cases hk : k = σ.symm j
    · subst hk
      simp [autMatrix]
    · have hne : σ k ≠ j := by
        intro h
        apply hk
        rw [← h, SimpleGraph.Iso.symm_apply_apply]
      simp [autMatrix, hk, hne]
  simp_rw [hterm]
  simp

lemma autMatrix_mul_adjMatrix' {G : SimpleGraph V} [DecidableRel G.Adj] (σ : SimpleGraph.Aut G) :
    autMatrix σ * G.adjMatrix ℝ = G.adjMatrix ℝ * autMatrix σ := by
  ext i j
  rw [autMatrix_mul_apply, mul_autMatrix_apply']
  have h : G.Adj (σ i) j ↔ G.Adj i (σ.symm j) := by
    have := σ.map_rel_iff (a := i) (b := σ.symm j)
    rw [SimpleGraph.Iso.apply_symm_apply] at this
    exact this
  simp [SimpleGraph.adjMatrix_apply, h]

lemma onesMatrix_mul_autMatrix' {G : SimpleGraph V} (σ : SimpleGraph.Aut G) :
    onesMatrix V * autMatrix σ = onesMatrix V := by
  ext i j
  rw [mul_autMatrix_apply']
  simp [onesMatrix]

omit [Fintype V] in
lemma autMatrix_one {G : SimpleGraph V} : autMatrix (1 : SimpleGraph.Aut G) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [autMatrix]
  · simp [autMatrix, hij]

lemma autMatrix_mul {G : SimpleGraph V} (σ τ : SimpleGraph.Aut G) :
    autMatrix (σ * τ) = autMatrix τ * autMatrix σ := by
  ext i j
  rw [autMatrix_mul_apply]
  rfl

lemma autMatrix_pow {G : SimpleGraph V} (σ : SimpleGraph.Aut G) (n : ℕ) :
    autMatrix (σ ^ n) = autMatrix σ ^ n := by
  induction n with
  | zero => simp [autMatrix_one]
  | succ n ih => rw [pow_succ, autMatrix_mul, ih, pow_succ']

omit [DecidableEq V] in
lemma sum_pow_mul_self (P : Matrix V V ℝ) [DecidableEq V] (n : ℕ) (hP : P ^ n = 1) :
    (∑ j ∈ Finset.range n, P ^ j) * (∑ j ∈ Finset.range n, P ^ j) =
      (n : ℝ) • ∑ j ∈ Finset.range n, P ^ j := by
  set S := ∑ j ∈ Finset.range n, P ^ j with hS
  have hPS : P * S = S := by
    rw [hS, Finset.mul_sum]
    have h1 : ∑ j ∈ Finset.range n, P * P ^ j = ∑ j ∈ Finset.range n, P ^ (j + 1) :=
      Finset.sum_congr rfl fun j _ => (pow_succ' P j).symm
    rw [h1]
    have h2 := Finset.sum_range_succ (fun j => P ^ j) n
    have h3 := Finset.sum_range_succ' (fun j => P ^ j) n
    rw [h2] at h3
    simp only [pow_zero] at h3
    rw [hP] at h3
    exact add_right_cancel h3.symm
  have hpow : ∀ j : ℕ, P ^ j * S = S := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, Matrix.mul_assoc, hPS, ih]
  calc S * S = (∑ j ∈ Finset.range n, P ^ j) * S := by rw [hS]
    _ = ∑ j ∈ Finset.range n, P ^ j * S := Finset.sum_mul _ _ _
    _ = ∑ _j ∈ Finset.range n, S := Finset.sum_congr rfl fun j _ => hpow j
    _ = (n : ℝ) • S := by rw [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]

theorem cyclic_trace_identity {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G)
    (σ : SimpleGraph.Aut G) {n : ℕ} (hn : 0 < n) (hσ : σ ^ n = 1) :
    ∃ m : ℕ, ∑ j ∈ Finset.range n,
        ((movedToNeighborFinset (σ ^ j)).card + 4 * (fixedFinset (σ ^ j)).card) =
      7 * n * m + 18 * n := by
  set A := G.adjMatrix ℝ with hA
  set J := onesMatrix V with hJ
  set P := autMatrix σ with hP
  have hcard : (Fintype.card V : ℝ) = 99 := by
    have := hG.card_eq
    exact_mod_cast this
  have hAA : A * A = (2 : ℝ) • J + (12 : ℝ) • (1 : Matrix V V ℝ) - A := by
    have h := srg_adj_sq hG
    dsimp only at h
    have h' : A * A + (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) • A +
        (((2 : ℕ) : ℝ) - ((14 : ℕ) : ℝ)) • (1 : Matrix V V ℝ) = ((2 : ℕ) : ℝ) • J := h
    push_cast at h'
    have h'' : A * A = (2 : ℝ) • J - ((2 : ℝ) - 1) • A - ((2 : ℝ) - 14) • (1 : Matrix V V ℝ) := by
      rw [← h']
      abel
    rw [h'']
    module
  have hAJ : A * J = (14 : ℝ) • J := by
    have h := srg_adj_mul_onesMatrix hG
    simpa using h
  have hJA : J * A = (14 : ℝ) • J := by
    have h := srg_onesMatrix_mul_adj hG
    simpa using h
  have hJJ : J * J = (99 : ℝ) • J := by
    rw [hJ, onesMatrix_mul_self, hcard]
  set E : Matrix V V ℝ := (1 / 7 : ℝ) • (A + (4 : ℝ) • (1 : Matrix V V ℝ)) - (2 / 77 : ℝ) • J
    with hE
  have hEE : E * E = E := by
    simp only [hE, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hAA, hAJ, hJA, hJJ,
      smul_smul, smul_add, smul_sub]
    module
  have hcomm : ∀ τ : SimpleGraph.Aut G, autMatrix τ * E = E * autMatrix τ := by
    intro τ
    have hPA := autMatrix_mul_adjMatrix' τ
    have hPJ := autMatrix_mul_onesMatrix τ
    have hJP := onesMatrix_mul_autMatrix' τ
    simp only [hE, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hA, hJ, hPA, hPJ, hJP]
  have hPn : P ^ n = 1 := by
    rw [hP, ← autMatrix_pow, hσ, autMatrix_one]
  set S := ∑ j ∈ Finset.range n, P ^ j with hS
  have hSS : S * S = (n : ℝ) • S := sum_pow_mul_self P n hPn
  have hSE : S * E = E * S := by
    rw [hS, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hP, ← autMatrix_pow]
    exact hcomm (σ ^ j)
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact ne_of_gt this
  set Q : Matrix V V ℝ := (1 / (n : ℝ)) • (S * E) with hQ
  have hQQ : Q * Q = Q := by
    have h1 : S * E * (S * E) = (n : ℝ) • (S * E) := by
      calc S * E * (S * E) = S * (E * S) * E := by simp only [Matrix.mul_assoc]
        _ = S * (S * E) * E := by rw [hSE]
        _ = S * S * (E * E) := by simp only [Matrix.mul_assoc]
        _ = (n : ℝ) • (S * E) := by rw [hSS, hEE, Matrix.smul_mul]
    rw [hQ, Matrix.smul_mul, Matrix.mul_smul, h1, smul_smul, smul_smul]
    congr 1
    field_simp
  obtain ⟨m, hm⟩ := exists_nat_trace_of_idempotent Q hQQ
  have htrA : A.trace = 0 := by
    simp [Matrix.trace, hA, G.not_adj_self]
  have htrJ : J.trace = 99 := by
    rw [hJ, trace_onesMatrix, hcard]
  have htr1 : (1 : Matrix V V ℝ).trace = 99 := by
    rw [Matrix.trace_one, hcard]
  have htrPE : ∀ τ : SimpleGraph.Aut G, (autMatrix τ * E).trace =
      (((movedToNeighborFinset τ).card : ℝ) + 4 * ((fixedFinset τ).card : ℝ) - 18) / 7 := by
    intro τ
    have h1 : (autMatrix τ).trace = ((fixedFinset τ).card : ℝ) := trace_autMatrix τ
    have h2 : (autMatrix τ * A).trace = ((movedToNeighborFinset τ).card : ℝ) :=
      trace_autMatrix_mul_adjMatrix τ
    have h3 : autMatrix τ * J = J := autMatrix_mul_onesMatrix τ
    simp only [hE, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.mul_sub,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, h1, h2, h3, htrJ, smul_eq_mul]
    ring
  have htrQ : Q.trace = (1 / (n : ℝ)) * ∑ j ∈ Finset.range n,
      ((((movedToNeighborFinset (σ ^ j)).card : ℝ) + 4 * ((fixedFinset (σ ^ j)).card : ℝ) - 18)
        / 7) := by
    rw [hQ, Matrix.trace_smul, smul_eq_mul, hS, Finset.sum_mul, Matrix.trace_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hP, ← autMatrix_pow]
    exact htrPE (σ ^ j)
  rw [htrQ] at hm
  refine ⟨m, ?_⟩
  have hsum : (∑ j ∈ Finset.range n,
      ((((movedToNeighborFinset (σ ^ j)).card : ℝ) + 4 * ((fixedFinset (σ ^ j)).card : ℝ) - 18)
        / 7)) = (n : ℝ) * m := by
    field_simp at hm ⊢
    linarith
  have hsum2 : (∑ j ∈ Finset.range n,
      (((movedToNeighborFinset (σ ^ j)).card : ℝ) + 4 * ((fixedFinset (σ ^ j)).card : ℝ))) =
      7 * (n : ℝ) * m + 18 * n := by
    have h1 : (∑ j ∈ Finset.range n,
        ((((movedToNeighborFinset (σ ^ j)).card : ℝ) + 4 * ((fixedFinset (σ ^ j)).card : ℝ) - 18)
          / 7)) = (1 / 7) * ((∑ j ∈ Finset.range n,
        (((movedToNeighborFinset (σ ^ j)).card : ℝ) + 4 * ((fixedFinset (σ ^ j)).card : ℝ))) -
          18 * n) := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      ring
    rw [h1] at hsum
    linarith
  have hcast : ((∑ j ∈ Finset.range n,
      ((movedToNeighborFinset (σ ^ j)).card + 4 * (fixedFinset (σ ^ j)).card) : ℕ) : ℝ) =
      ((7 * n * m + 18 * n : ℕ) : ℝ) := by
    push_cast
    exact hsum2
  exact_mod_cast hcast

end CyclicTrace

end Conway99
