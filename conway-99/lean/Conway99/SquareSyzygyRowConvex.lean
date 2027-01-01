module

public import Conway99.SquareSyzygyRowCost

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {d n m k : ℕ}
local notation "δ" => squareSyzygyRowIncrement
local notation "F" => squareSyzygyRowCost

lemma squareSyzygy_cost_lower (b : 0 < d) (u : m ≤ n) :
    ((n:ℚ) - m) * (δ) d m ≤ (F) d n - (F) d m := by
  induction n, u using Nat.le_induction with
  | base => simp
  | succ n a ih =>
    rw [squareSyzygyRowCost, Nat.cast_succ]
    linarith [squareSyzygy_increment_mono b a]

lemma squareSyzygy_cost_upper (b : 0 < d) (m : ℕ) :
    (F) d m ≤ (m : ℚ) * (δ) d m := by
  induction m with
  | zero => simp [squareSyzygyRowCost]
  | succ m ih =>
    rw [squareSyzygyRowCost,Nat.cast_succ]
    have w := mul_le_mul_of_nonneg_left (squareSyzygy_increment_mono b (Nat.le_succ m))
      (show (0:ℚ) ≤ m + (1:ℚ) by positivity)
    linarith

lemma squareSyzygy_cost_ratio (b : 0 < d) (u : m ≤ n) :
    (n:ℚ) * (F) d m ≤ (m:ℚ) * (F) d n := by
  have a := mul_le_mul_of_nonneg_left (squareSyzygy_cost_upper b m)
    (show (0:ℚ) ≤ (n:ℚ) - m from sub_nonneg.mpr (by exact_mod_cast u))
  have c := mul_le_mul_of_nonneg_left (squareSyzygy_cost_lower b u)
    (show (0:ℚ) ≤ m by positivity)
  nlinarith

theorem squareSyzygy_cost_drop (b : 0 < d) (u : k ≤ n) (v : m ≤ n) :
    ((n:ℚ) - m) * (F) d k ≤ (k:ℚ) * ((F) d n - (F) d m) := by
  rcases le_total m k with a|a
  · linarith [squareSyzygy_cost_ratio b u,squareSyzygy_cost_ratio b a]
  have i : (F) d k ≤ (k:ℚ) * (δ) d m := (squareSyzygy_cost_upper b k).trans
    (mul_le_mul_of_nonneg_left (squareSyzygy_increment_mono b a) (by positivity))
  have p := mul_le_mul_of_nonneg_left i
    (show (0:ℚ) ≤ (n:ℚ) - m from sub_nonneg.mpr (by exact_mod_cast v))
  have q := mul_le_mul_of_nonneg_left (squareSyzygy_cost_lower b v)
    (show (0:ℚ) ≤ k by positivity)
  nlinarith

theorem squareSyzygy_cost_fall (b : 0 < d) (u : k < n) (v : m < n) :
    (δ) d k ≤ (F) d n - (F) d m := by
  cases n with
  | zero => omega
  | succ n =>
    rw [squareSyzygyRowCost]
    linarith [squareSyzygy_increment_mono b (Nat.le_of_lt_succ u),
      squareSyzygy_cost_mono d (Nat.le_of_lt_succ v)]

end Conway99.Correspondence
