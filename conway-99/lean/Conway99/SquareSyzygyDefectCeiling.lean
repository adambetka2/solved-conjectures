module

public import Conway99.SquareSyzygyPathModes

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

theorem squareSyzygy_shell_ceiling (h : G.IsSRGWith 99 14 1 2) (x : V) :
    finrank ℚ ((𝓢) x) ≤ 327 := by
  have l : 84 * squareSyzygyRowCost 12 19 < (328:ℚ) := by
    norm_num [squareSyzygyRowCost,squareSyzygyRowIncrement]
  have s : finrank ℚ ((𝓢) x) < 328 := by
    exact_mod_cast (squareSyzygy_shell_uniform h (x:=x) (k:=19)
      fun _ m => squareSyzygy_shell_nineteen h m).trans_lt l
  omega

theorem squareSyzygy_positive_ceiling (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (𝓔) ≤ 667 := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by rw [h.card]; decide)
  have a := squareSyzygy_positive_anchor h x
  have b := squareSyzygy_shell_ceiling h x
  omega

theorem squareSyzygy_change_defect (h : G.IsSRGWith 99 14 1 2) :
    squareSyzygyBlockChange h univ ≤ 765 + squareSyzygyRootDefect h := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by rw [h.card]; decide)
  have a := squareSyzygy_positive_change h x
  have b := squareSyzygy_shell_ceiling h x
  omega

theorem squareSyzygy_defect_ceiling (h : G.IsSRGWith 99 14 1 2) :
    99 * finrank ℚ (M) + squareSyzygyBlockLoss h univ ≤
      54524 + squareSyzygyRootDefect h := by
  have a := squareSyzygy_saving_change h
  have b := squareSyzygy_change_defect h
  omega

theorem squareSyzygy_defect_target (h : G.IsSRGWith 99 14 1 2)
    (b : squareSyzygyRootDefect h ≤ 24 + squareSyzygyBlockLoss h univ) :
    finrank ℚ (M) ≤ 550 := by
  have a := squareSyzygy_defect_ceiling h
  omega

theorem squareSyzygy_recovery_ceiling (p : SquareSyzygyRootRecovery h) :
    finrank ℚ (M) ≤ 550 := by
  exact squareSyzygy_defect_target h (by rw [squareSyzygy_recovery_defect p]; omega)

end Conway99.Correspondence
