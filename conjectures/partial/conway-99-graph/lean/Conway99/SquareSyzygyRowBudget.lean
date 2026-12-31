module

public import Conway99.SquareSyzygyNeighborCost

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
local notation "Λ" => squareSyzygyCostDrop (V:=V)

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma SquareSyzygyCopy.active_cost (p : SquareSyzygyCopy G S) (b : 0 < d)
    (u : ∀ i, 0 < (𝓑) S i → (𝓑) S x ≤ (𝓑) S i)
    (v : (𝓑) S x = k + 1) (m : j ∈ (𝓙) S x) :
    (δ) d k ≤ (Λ) d S x j := by
  have a := p.active_drop m
  have l := u j (Nat.zero_le _ |>.trans_lt a)
  exact squareSyzygy_cost_fall b (by omega) a

omit [DecidableRel G.Adj] in
lemma SquareSyzygyCopy.distant_cost (p : SquareSyzygyCopy G S) (b : 0 < d)
    (q : SquareSyzygyDistance S d) (u : ∀ i, 0 < (𝓑) S i → (𝓑) S x ≤ (𝓑) S i)
    (v : (𝓑) S x = k + 1) :
    (d + (k:ℚ)) * (δ) d k ≤ ∑ j ∈ (𝓙) S x, (Λ) d S x j := by
  have a := squareSyzygy_support_distance q (show 0 < (𝓑) S x by omega)
  have f : d + (k:ℚ) ≤ (((𝓙) S x).card:ℚ) := by
    exact_mod_cast (show d + k ≤ ((𝓙) S x).card by omega)
  refine (mul_le_mul_of_nonneg_right f (squareSyzygy_increment_nonneg _ _)).trans ?_
  have t := sum_le_sum (s:=(𝓙) S x) (fun _ m => p.active_cost b u v m)
  rwa [sum_const,nsmul_eq_mul] at t

theorem SquareSyzygyCopy.total_drop (p : SquareSyzygyCopy G S)
    (h : G.IsSRGWith 99 14 1 2) (b : 0 < d) (q : SquareSyzygyDistance S d)
    (a : 0 < (𝓑) S x) (u : ∀ i, 0 < (𝓑) S i → (𝓑) S x ≤ (𝓑) S i) :
    ((𝓑) S x : ℚ) ≤ ∑ j, (Λ) d S x j := by
  obtain ⟨k,v⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  have l : Disjoint ((𝓛) x) ((𝓙) S x) := by
    refine disjoint_left.mpr ?_
    intro j e m
    exact (p.active_edge m).2 ((G.mem_neighborFinset _ _).mp e)
  have c : x ∉ (𝓛) x ∪ (𝓙) S x := by
    intro w
    rcases mem_union.mp w with m|m
    · exact (G.mem_neighborFinset _ _).mp m |>.ne rfl
    exact (p.active_edge m).1 rfl
  have s := sum_le_sum_of_subset_of_nonneg
    (subset_univ (insert x ((𝓛) x ∪ (𝓙) S x))) (fun j _ _ => squareSyzygy_cost_positive d S x j)
  rw [sum_insert c,sum_union l,squareSyzygy_cost_self] at s
  have f := p.neighbor_cost h b a u
  have g := p.distant_cost b q u v
  rw [v] at f s ⊢
  rw [Nat.cast_succ]
  linarith [squareSyzygy_cost_balance d k]

end Conway99.Correspondence
