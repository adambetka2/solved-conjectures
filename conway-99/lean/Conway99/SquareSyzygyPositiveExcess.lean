module

public import Conway99.SquareSyzygyPositiveDefect

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

variable {X Y Z : Matrix V V ℚ} {h : G.IsSRGWith 99 14 1 2}

local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G
local notation "𝓐" => Matrix V V ℚ
local notation "𝓡" => squareSyzygyFormRow (V:=V)
variable {S T : Submodule ℚ (Matrix V V ℚ)}
local notation "𝓓" => squareSyzygyDelete (V:=V)
local notation "𝓑" => squareSyzygyRowRank (V:=V)
local notation "𝓛" => G.neighborFinset
local notation "𝓙" => squareSyzygyActive (V:=V)
variable {P : Finset V} {f : V → ℚ}
local notation "𝓟" => squareSyzygyPositive (V:=V)
local notation "𝓔" => squareSyzygyPositiveSigns G
local notation "Ω" => eigenspaceE G
variable {r : Cells.Root G x false} {a₀ : Fin 7}
local notation "𝓢" => squareSyzygyPositiveShell G

noncomputable def squareSyzygyShellExcess (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (x : V) := ∑ i ∈ across G x,
      (squareSyzygyRowRank (squareSyzygyPositiveShell G x) i - 13)

local notation "F" => squareSyzygyRowCost

lemma squareSyzygy_cost_thirteen : 84 * (F) 12 13 < (823:ℚ) / 4 := by
  norm_num [squareSyzygyRowCost,squareSyzygyRowIncrement]

lemma squareSyzygy_cost_excess (n : ℕ) :
    (F) 12 n ≤ (F) 12 13 + ((n - 13 : ℕ):ℚ) / 4 := by
  induction n with
  | zero =>
    simp only [squareSyzygyRowCost,Nat.zero_sub,Nat.cast_zero,zero_div,add_zero]
    exact squareSyzygy_cost_nonneg 12 13
  | succ n ih =>
    by_cases v : n+1 ≤ 13
    · exact (squareSyzygy_cost_mono 12 v).trans (le_add_of_nonneg_right (by positivity))
    rw [show n + 1 - 13 = n - 13 + 1 by omega,Nat.cast_succ,squareSyzygyRowCost]
    linarith [squareSyzygy_increment_upper (by decide : 0 < 12) n]

theorem squareSyzygy_positive_excess (h : G.IsSRGWith 99 14 1 2) (x : V) :
    4 * finrank ℚ ((𝓢) x) ≤ 822 + squareSyzygyShellExcess G x := by
  have t := (squareSyzygy_shell_cost h x).trans
    (sum_le_sum (s:=across G x) fun _ _ => squareSyzygy_cost_excess _)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,count_across h,Nat.cast_ofNat,← sum_div,
    ← Nat.cast_sum] at t
  change (finrank ℚ ((𝓢) x):ℚ) ≤ 84 * (F) 12 13 + (squareSyzygyShellExcess G x:ℚ) / 4 at t
  have w : 4 * finrank ℚ ((𝓢) x) < 823 + squareSyzygyShellExcess G x := by
    exact_mod_cast (show 4 * (finrank ℚ ((𝓢) x):ℚ) < 823 + (squareSyzygyShellExcess G x:ℚ)
      by linarith [squareSyzygy_cost_thirteen])
  omega

theorem squareSyzygy_excess_target (h : G.IsSRGWith 99 14 1 2)
    (a : squareSyzygyShellExcess G x + 4 * squareSyzygyRootDefect h ≤
      49 + 4 * squareSyzygyBlockLoss h univ) : finrank ℚ (M) ≤ 550 := by
  have s := squareSyzygy_positive_excess h x
  apply squareSyzygy_positive_target h (x:=x)
  omega

end Conway99.Correspondence
