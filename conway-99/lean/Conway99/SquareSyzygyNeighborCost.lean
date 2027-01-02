module

public import Conway99.SquareSyzygyRowConvex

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
local notation "δ" => squareSyzygyRowIncrement
local notation "F" => squareSyzygyRowCost
variable {d k : ℕ}

noncomputable def squareSyzygyCostDrop (d : ℕ) (S : Submodule ℚ (Matrix V V ℚ)) (x j : V) :=
  squareSyzygyRowCost d (squareSyzygyRowRank S j) -
    squareSyzygyRowCost d (squareSyzygyRowRank (squareSyzygyDelete S x) j)

local notation "Λ" => squareSyzygyCostDrop (V:=V)

omit [DecidableEq V] in
lemma squareSyzygy_cost_positive (d : ℕ) (S : Submodule ℚ (Matrix V V ℚ)) (x j : V) :
    0 ≤ (Λ) d S x j :=
  sub_nonneg.mpr (squareSyzygy_cost_mono d (squareSyzygy_row_mono inf_le_left _))

omit [DecidableEq V] in
lemma squareSyzygy_cost_self (d : ℕ) (S : Submodule ℚ (Matrix V V ℚ)) (x : V) :
    (Λ) d S x x = (F) d ((𝓑) S x) := by
  rw [squareSyzygyCostDrop,squareSyzygy_deleted_zero,squareSyzygyRowCost,sub_zero]

omit [DecidableEq V] in
lemma squareSyzygy_cost_step (b : 0 < d)
    (u : ∀ i, 0 < (𝓑) S i → (𝓑) S x ≤ (𝓑) S i) (j : V) :
    (((𝓑) S j : ℚ) - ((𝓑) ((𝓓) S x) j : ℚ)) * (F) d ((𝓑) S x) ≤
      ((𝓑) S x : ℚ) * (Λ) d S x j := by
  have t := squareSyzygy_row_mono (show (𝓓) S x ≤ S from inf_le_left) j
  by_cases a : (𝓑) S j = 0
  · have c := Nat.eq_zero_of_le_zero (t.trans_eq a)
    simp [squareSyzygyCostDrop,a,c]
  exact squareSyzygy_cost_drop b (u j (Nat.pos_of_ne_zero a)) t

theorem SquareSyzygyCopy.neighbor_cost (p : SquareSyzygyCopy G S)
    (h : G.IsSRGWith 99 14 1 2) (b : 0 < d) (a : 0 < (𝓑) S x)
    (u : ∀ i, 0 < (𝓑) S i → (𝓑) S x ≤ (𝓑) S i) :
    2 * (F) d ((𝓑) S x) ≤ ∑ j ∈ G.neighborFinset x, (Λ) d S x j := by
  have l : 2 * ((𝓑) S x : ℚ) + ∑ j ∈ G.neighborFinset x, ((𝓑) ((𝓓) S x) j : ℚ) ≤
      ∑ j ∈ G.neighborFinset x, ((𝓑) S j : ℚ) := by
    exact_mod_cast p.neighbor_loss h x
  have s := sum_le_sum (s:=G.neighborFinset x) (fun j _ => squareSyzygy_cost_step b u j)
  rw [← sum_mul,← mul_sum,sum_sub_distrib] at s
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < (𝓑) S x by exact_mod_cast a)
  refine le_trans ?_ s
  rw [← mul_assoc,mul_comm ((𝓑) S x : ℚ) 2]
  exact mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr l) (squareSyzygy_cost_nonneg _ _)

end Conway99.Correspondence
