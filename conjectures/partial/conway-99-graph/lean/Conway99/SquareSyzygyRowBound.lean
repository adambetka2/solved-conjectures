module

public import Conway99.SquareSyzygyRowBudget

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

theorem SquareSyzygyCopy.dimension (p : SquareSyzygyCopy G S)
    (h : G.IsSRGWith 99 14 1 2) (b : 0 < d) (q : SquareSyzygyDistance S d) :
    (finrank ℚ S : ℚ) ≤ ∑ j, (F) d ((𝓑) S j) := by
  induction e : finrank ℚ S using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases v : finrank ℚ S = 0
    · rw [← e,v,Nat.cast_zero]
      exact sum_nonneg fun _ _ => squareSyzygy_cost_nonneg _ _
    obtain ⟨x,a,u⟩ := squareSyzygy_smallest_row (Nat.pos_of_ne_zero v)
    have m : (𝓓) S x ≤ S := inf_le_left
    have r := squareSyzygy_delete_rank S x
    have t := ih (finrank ℚ ((𝓓) S x)) (by omega) (p.mono m) (q.mono m) rfl
    have z := p.total_drop h b q a u
    unfold squareSyzygyCostDrop at z
    rw [sum_sub_distrib] at z
    rw [← e,← r,Nat.cast_add]
    linarith

theorem SquareSyzygyCopy.uniform (p : SquareSyzygyCopy G S)
    (h : G.IsSRGWith 99 14 1 2) (b : 0 < d) (q : SquareSyzygyDistance S d)
    (u : ∀ i ∈ H, (𝓑) S i ≤ k) (v : ∀ i ∉ H, (𝓑) S i = 0) :
    (finrank ℚ S : ℚ) ≤ (H.card : ℚ) * (F) d k := by
  have t := p.dimension h b q
  rw [← sum_subset (subset_univ H) (fun i _ a => show (F) d ((𝓑) S i) = 0 by
    rw [v i a,squareSyzygyRowCost])] at t
  refine t.trans ?_
  have a := sum_le_sum (s:=H) (fun i m => squareSyzygy_cost_mono d (u i m))
  rwa [sum_const,nsmul_eq_mul] at a

omit [DecidableEq V] in
lemma squareSyzygy_one_distance (S : Submodule ℚ (Matrix V V ℚ)) :
    SquareSyzygyDistance S 1 := by
  intro Z _ i p
  apply card_pos.mpr
  by_contra v
  apply p
  funext j
  by_contra e
  exact v ⟨j,squareSyzygy_nonzero.mpr e⟩

lemma squareSyzygy_increment_one (n : ℕ) : (δ) 1 n = 1 / 4 := by
  induction n with
  | zero => norm_num [squareSyzygyRowIncrement]
  | succ n ih =>
    rw [squareSyzygyRowIncrement,ih]
    exact (div_eq_iff (by positivity)).mpr (by push_cast; ring)

lemma squareSyzygy_cost_one (n : ℕ) : (F) 1 n = (n:ℚ) / 4 := by
  induction n with
  | zero => simp [squareSyzygyRowCost]
  | succ n ih =>
    rw [squareSyzygyRowCost,ih,squareSyzygy_increment_one,Nat.cast_succ]
    ring

theorem SquareSyzygyCopy.four (p : SquareSyzygyCopy G S) (h : G.IsSRGWith 99 14 1 2) :
    4 * finrank ℚ S ≤ ∑ i, (𝓑) S i := by
  have t := p.dimension h (by decide : 0 < 1) (squareSyzygy_one_distance S)
  simp_rw [squareSyzygy_cost_one] at t
  rw [← sum_div,le_div_iff₀ (by norm_num),mul_comm] at t
  exact_mod_cast t

end Conway99.Correspondence
