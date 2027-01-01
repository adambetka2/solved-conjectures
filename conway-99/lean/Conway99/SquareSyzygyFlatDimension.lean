module

public import Conway99.SquareSyzygyOuterMinimum

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}



theorem squareSyzygy_free_grid_bound (h : G.IsSRGWith 99 14 1 2) :
    5 * squareSyzygyFreeFlat h ≤ 19481 + 4 * (Diagonal.grids G).card := by
  obtain ⟨g,p,e⟩ := squareSyzygy_flat_budget h
  have v := squareSyzygy_excess_nonpos h p
  omega

theorem squareSyzygy_flat_dimension (h : G.IsSRGWith 99 14 1 2) :
    squareSyzygyFreeFlat h ≤ 3997 := by
  have v := squareSyzygy_free_grid_bound h
  have l := grid_limit h
  omega

theorem squareSyzygy_load_change (h : G.IsSRGWith 99 14 1 2) :
    99 * finrank ℚ (squareSpace G) + squareSyzygyBlockLoss h univ ≤
      53893 + squareSyzygyBlockChange h univ := by
  have v := squareSyzygy_flat_dimension h
  have l := squareSyzygy_free_balance h
  omega

theorem squareSyzygy_load_exchange (h : G.IsSRGWith 99 14 1 2) :
    98 * finrank ℚ (squareSpace G) + squareSyzygyBlockLoss h univ ≤
      53991 + squareSyzygyCurvatureRank h univ := by
  have v := squareSyzygy_flat_dimension h
  have l := squareSyzygy_exchange_balance h
  omega

theorem squareSyzygy_change_target (h : G.IsSRGWith 99 14 1 2)
    (q : squareSyzygyBlockChange h univ ≤ 655 + squareSyzygyBlockLoss h univ) :
    finrank ℚ (squareSpace G) ≤ 550 := by
  have a := squareSyzygy_load_change h
  omega

theorem squareSyzygy_exchange_target (h : G.IsSRGWith 99 14 1 2)
    (q : squareSyzygyCurvatureRank h univ ≤ 6 + squareSyzygyBlockLoss h univ) :
    finrank ℚ (squareSpace G) ≤ 550 := by
  have a := squareSyzygy_load_exchange h
  omega

end Conway99.Correspondence
