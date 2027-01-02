module

public import Conway99.SquareSyzygySavingTotal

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

theorem squareSyzygy_saving_change (h : G.IsSRGWith 99 14 1 2) :
    99 * finrank ℚ (M) + squareSyzygyBlockLoss h univ ≤
      53759 + squareSyzygyBlockChange h univ := by
  have a := squareSyzygy_free_balance h
  have b := squareSyzygy_flat_ceiling h
  omega

theorem squareSyzygy_saving_weight (h : G.IsSRGWith 99 14 1 2) (u : V → ℚ) :
    100 * finrank ℚ (M) + squareSyzygyBlockLoss h univ ≤
      54849 + finrank ℚ (negativeTests G) + squareSyzygyWeightNullity h u := by
  have a := squareSyzygy_saving_change h
  have b := squareSyzygy_weight_change h u
  omega

theorem squareSyzygy_saving_exchange (h : G.IsSRGWith 99 14 1 2) :
    98 * finrank ℚ (M) + squareSyzygyBlockLoss h univ ≤
      53857 + squareSyzygyCurvatureRank h univ := by
  have a := squareSyzygy_exchange_balance h
  have b := squareSyzygy_flat_ceiling h
  omega

theorem squareSyzygy_saving_target (h : G.IsSRGWith 99 14 1 2)
    (q : squareSyzygyBlockChange h univ ≤ 789 + squareSyzygyBlockLoss h univ ∨
      squareSyzygyCurvatureRank h univ ≤ 140 + squareSyzygyBlockLoss h univ ∨
      ∃ u : V → ℚ, finrank ℚ (negativeTests G) + squareSyzygyWeightNullity h u ≤
        250 + squareSyzygyBlockLoss h univ) :
    finrank ℚ (M) ≤ 550 := by
  rcases q with a|b|⟨u,c⟩
  · have d := squareSyzygy_saving_change h
    omega
  · have d := squareSyzygy_saving_exchange h
    omega
  have d := squareSyzygy_saving_weight h u
  omega

theorem squareSyzygy_twenty_target (h : G.IsSRGWith 99 14 1 2)
    (b : ∀ i ∈ across G x, (𝓑) ((𝓢) x) i ≤ 20)
    (q : squareSyzygyRootDefect h ≤ 4 + squareSyzygyBlockLoss h univ) :
    finrank ℚ (M) ≤ 550 := by
  have l : 84 * squareSyzygyRowCost 12 20 < (348:ℚ) := by
    norm_num [squareSyzygyRowCost,squareSyzygyRowIncrement]
  have s : finrank ℚ ((𝓢) x) < 348 := by
    exact_mod_cast (squareSyzygy_shell_uniform h b).trans_lt l
  have a := squareSyzygy_positive_change h x
  have d := squareSyzygy_saving_change h
  omega

end Conway99.Correspondence
