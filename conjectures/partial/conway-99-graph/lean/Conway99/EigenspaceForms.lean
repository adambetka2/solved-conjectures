module

public import Conway99.SrgSpectral

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

local notation "ones" => (Matrix.of fun _ _ => (1 : ℝ) : Matrix V V ℝ)

omit [DecidableEq V] in
theorem form_nonneg_of_mul_self (M : Matrix V V ℝ) (hM : Mᵀ = M) (c : ℝ) (h : M * M = c • M)
    (g : V → ℝ) : 0 ≤ c * (g ⬝ᵥ M *ᵥ g) := by
  have e : c * (g ⬝ᵥ M *ᵥ g) = (M *ᵥ g) ⬝ᵥ (M *ᵥ g) := by
    calc c * (g ⬝ᵥ M *ᵥ g) = g ⬝ᵥ (c • M) *ᵥ g := by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      _ = g ⬝ᵥ M *ᵥ (M *ᵥ g) := by rw [← h, Matrix.mulVec_mulVec]
      _ = (g ᵥ* M) ⬝ᵥ (M *ᵥ g) := by rw [Matrix.dotProduct_mulVec]
      _ = (M *ᵥ g) ⬝ᵥ (M *ᵥ g) := by rw [← Matrix.mulVec_transpose, hM]
  rw [e]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem srg_shifted_mul_self {v k lam mu : ℕ} (hG : IsStronglyRegular G v k lam mu) (hv : 0 < v)
    (θ τ c : ℝ) (hs : θ + τ = (lam : ℝ) - mu) (hp : θ * τ = (mu : ℝ) - k)
    (hk : (k : ℝ) - θ ≠ 0) (hc : c * ((k : ℝ) - θ) = mu) :
    (G.adjMatrix ℝ - τ • (1 : Matrix V V ℝ) - c • ones) *
        (G.adjMatrix ℝ - τ • (1 : Matrix V V ℝ) - c • ones) =
      (θ - τ) • (G.adjMatrix ℝ - τ • (1 : Matrix V V ℝ) - c • ones) := by
  have hAA : G.adjMatrix ℝ * G.adjMatrix ℝ =
      ((lam : ℝ) - mu) • G.adjMatrix ℝ + ((k : ℝ) - mu) • (1 : Matrix V V ℝ) +
        (mu : ℝ) • ones := by
    have h := srg_adj_sq hG
    have h2 : G.adjMatrix ℝ * G.adjMatrix ℝ =
        (mu : ℝ) • ones - ((mu : ℝ) - lam) • G.adjMatrix ℝ -
          ((mu : ℝ) - k) • (1 : Matrix V V ℝ) := by
      rw [← h]
      abel
    rw [h2]
    module
  have hAJ : G.adjMatrix ℝ * ones = (k : ℝ) • ones := by
    ext x w
    have h := congrFun (srg_adj_mulVec_ones hG) x
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_one] at h
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul]
    exact h
  have hJA : ones * G.adjMatrix ℝ = (k : ℝ) • ones := by
    ext x w
    have h := congrFun (srg_adj_mulVec_ones hG) w
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_one] at h
    simp only [Matrix.mul_apply, Matrix.of_apply, one_mul, mul_one, Matrix.smul_apply,
      smul_eq_mul]
    rw [← h]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
  have hJJ : ones * ones = (v : ℝ) • ones := by
    ext x w
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hG.card_eq]
  have hpar : (k : ℝ) ^ 2 = ((lam : ℝ) - mu) * k + ((k : ℝ) - mu) + mu * v := by
    have e1 : G.adjMatrix ℝ * G.adjMatrix ℝ * ones = ((k : ℝ) ^ 2) • ones := by
      rw [Matrix.mul_assoc, hAJ, mul_smul_comm, hAJ, smul_smul]
      congr 1
      ring
    have e2 : G.adjMatrix ℝ * G.adjMatrix ℝ * ones =
        (((lam : ℝ) - mu) * k + ((k : ℝ) - mu) + mu * v) • ones := by
      rw [hAA]
      simp only [add_mul, smul_mul_assoc, Matrix.one_mul, hAJ, hJJ]
      module
    obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.mp (by rw [hG.card_eq]; exact hv)
    have h := congrFun (congrFun (e1.symm.trans e2) x) x
    simpa using h
  have hE : (mu : ℝ) - 2 * c * k + (θ + τ) * c + c ^ 2 * v = 0 := by
    have h : ((mu : ℝ) - 2 * c * k + (θ + τ) * c + c ^ 2 * v) * ((k : ℝ) - θ) ^ 2 = 0 := by
      linear_combination (-2 * k * ((k : ℝ) - θ) + (θ + τ) * ((k : ℝ) - θ) +
        (c * ((k : ℝ) - θ) + mu) * v) * hc + (mu * k : ℝ) * hs - (mu : ℝ) * hp - (mu : ℝ) * hpar
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hk
  have h1 : (G.adjMatrix ℝ - τ • (1 : Matrix V V ℝ) - c • ones) *
      (G.adjMatrix ℝ - τ • (1 : Matrix V V ℝ) - c • ones) =
      ((lam : ℝ) - mu - 2 * τ) • G.adjMatrix ℝ + ((k : ℝ) - mu + τ ^ 2) • (1 : Matrix V V ℝ) +
        ((mu : ℝ) - 2 * c * k + 2 * τ * c + c ^ 2 * v) • ones := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
      hAA, hAJ, hJA, hJJ]
    module
  rw [h1, show (lam : ℝ) - mu - 2 * τ = θ - τ by linarith,
    show (k : ℝ) - mu + τ ^ 2 = -((θ - τ) * τ) by linear_combination hp,
    show (mu : ℝ) - 2 * c * k + 2 * τ * c + c ^ 2 * v = -((θ - τ) * c) by linear_combination hE]
  module

theorem srg_form_nonneg {v k lam mu : ℕ} (hG : IsStronglyRegular G v k lam mu) (hv : 0 < v)
    (θ τ c : ℝ) (hs : θ + τ = (lam : ℝ) - mu) (hp : θ * τ = (mu : ℝ) - k)
    (hk : (k : ℝ) - θ ≠ 0) (hc : c * ((k : ℝ) - θ) = mu) (g : V → ℝ) :
    0 ≤ (θ - τ) * (g ⬝ᵥ (G.adjMatrix ℝ - τ • (1 : Matrix V V ℝ) - c • ones) *ᵥ g) := by
  refine form_nonneg_of_mul_self _ ?_ _ (srg_shifted_mul_self hG hv θ τ c hs hp hk hc) g
  ext x w
  simp [SimpleGraph.adjMatrix_apply, Matrix.one_apply, G.adj_comm, eq_comm]

theorem form_neg_four_nonneg (hG : IsConway99 G) (g : V → ℝ) :
    0 ≤ ∑ x, ∑ w, g x * g w * (if x = w then (28 : ℝ) else if G.Adj x w then -8 else 1) := by
  have hG' : IsStronglyRegular G 99 14 1 2 := hG
  have h := srg_form_nonneg hG' (by norm_num) (-4) 3 (1 / 9) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) g
  have hK : ∀ x w, (if x = w then (28 : ℝ) else if G.Adj x w then -8 else 1) =
      -9 * (G.adjMatrix ℝ - (3 : ℝ) • (1 : Matrix V V ℝ) - (1 / 9 : ℝ) • ones) x w := by
    intro x w
    simp only [Matrix.sub_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul]
    by_cases hxw : x = w
    · subst hxw
      norm_num [G.loopless x]
    · by_cases ha : G.Adj x w <;> norm_num [hxw, ha]
  have e : ∑ x, ∑ w, g x * g w * (if x = w then (28 : ℝ) else if G.Adj x w then -8 else 1) =
      (9 / 7) * ((-4 - 3) * (g ⬝ᵥ (G.adjMatrix ℝ - (3 : ℝ) • (1 : Matrix V V ℝ) -
        (1 / 9 : ℝ) • ones) *ᵥ g)) := by
    simp only [hK, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [e]
  exact mul_nonneg (by norm_num) h

theorem form_three_nonneg (hG : IsConway99 G) (g : V → ℝ) :
    0 ≤ ∑ x, ∑ w, g x * g w * (if x = w then (42 : ℝ) else if G.Adj x w then 9 else -2) := by
  have hG' : IsStronglyRegular G 99 14 1 2 := hG
  have h := srg_form_nonneg hG' (by norm_num) 3 (-4) (2 / 11) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) g
  have hK : ∀ x w, (if x = w then (42 : ℝ) else if G.Adj x w then 9 else -2) =
      11 * (G.adjMatrix ℝ - (-4 : ℝ) • (1 : Matrix V V ℝ) - (2 / 11 : ℝ) • ones) x w := by
    intro x w
    simp only [Matrix.sub_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul]
    by_cases hxw : x = w
    · subst hxw
      norm_num [G.loopless x]
    · by_cases ha : G.Adj x w <;> norm_num [hxw, ha]
  have e : ∑ x, ∑ w, g x * g w * (if x = w then (42 : ℝ) else if G.Adj x w then 9 else -2) =
      (11 / 7) * ((3 - -4) * (g ⬝ᵥ (G.adjMatrix ℝ - (-4 : ℝ) • (1 : Matrix V V ℝ) -
        (2 / 11 : ℝ) • ones) *ᵥ g)) := by
    simp only [hK, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [e]
  exact mul_nonneg (by norm_num) h

end Conway99
