module

public import Conway99.SquareSyzygyRowDeletion

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {d n m k : ℕ}

def squareSyzygyRowIncrement (d : ℕ) : ℕ → ℚ
  | 0 => 1 / (d + 3 : ℚ)
  | n+1 => (1 + (d + (n : ℚ)) * squareSyzygyRowIncrement d n) / (d + (n : ℚ) + 4)

def squareSyzygyRowCost (d : ℕ) : ℕ → ℚ
  | 0 => 0
  | n+1 => squareSyzygyRowCost d n + squareSyzygyRowIncrement d n

local notation "δ" => squareSyzygyRowIncrement
local notation "F" => squareSyzygyRowCost

lemma squareSyzygy_increment_nonneg (d n : ℕ) : 0 ≤ (δ) d n := by
  induction n with
  | zero => rw [squareSyzygyRowIncrement]; positivity
  | succ n ih => rw [squareSyzygyRowIncrement]; positivity

lemma squareSyzygy_increment_eq (d n : ℕ) :
    (d + (n : ℚ) + 4) * (δ) d (n + 1) = 1 + (d + (n : ℚ)) * (δ) d n := by
  rw [squareSyzygyRowIncrement,mul_div_cancel₀ _ (by positivity)]

lemma squareSyzygy_increment_upper (b : 0 < d) (n : ℕ) : 4 * (δ) d n ≤ 1 := by
  induction n with
  | zero =>
    have u : (1:ℚ) ≤ d := by exact_mod_cast b
    rw [squareSyzygyRowIncrement,← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  | succ n ih =>
    apply le_of_mul_le_mul_left _ (show (0:ℚ) < d + (n : ℚ) + 4 by positivity)
    rw [mul_left_comm,squareSyzygy_increment_eq]
    nlinarith [mul_le_mul_of_nonneg_left ih (show (0 : ℚ) ≤ d + (n : ℚ) by positivity)]

lemma squareSyzygy_increment_mono (b : 0 < d) : Monotone ((δ) d) := by
  apply monotone_nat_of_le_succ
  intro n
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < d + (n : ℚ) + 4 by positivity)
  rw [squareSyzygy_increment_eq]
  nlinarith [squareSyzygy_increment_upper b n]

lemma squareSyzygy_cost_mono (d : ℕ) : Monotone ((F) d) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [squareSyzygyRowCost]
  exact le_add_of_nonneg_right (squareSyzygy_increment_nonneg d n)

lemma squareSyzygy_cost_nonneg (d n : ℕ) : 0 ≤ (F) d n :=
  squareSyzygy_cost_mono d (Nat.zero_le n)

theorem squareSyzygy_cost_balance (d n : ℕ) :
    3 * (F) d (n+1) + (d + (n:ℚ)) * (δ) d n = n + (1:ℚ) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,squareSyzygyRowCost,squareSyzygyRowIncrement,zero_add,add_zero]
    have w : (d + (3:ℚ)) * (1 / (d + (3:ℚ))) = 1 := mul_div_cancel₀ _ (by positivity)
    linarith
  | succ n ih =>
    rw [squareSyzygyRowCost,Nat.cast_succ]
    linarith [squareSyzygy_increment_eq d n]

end Conway99.Correspondence
