module

public import Conway99.SquareSyzygyCurvature

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal CornerForms TriangleForest

variable {X : Matrix V V ℚ} {w c d l r : V}

local notation "A" => G.adjMatrix ℚ
local notation "M" => squareSpace G

variable {h : G.IsSRGWith 99 14 1 2}

theorem squareSyzygy_exchange_fields (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    finrank ℚ (squareSyzygyFields h H) ≤
      98 + finrank ℚ (M) + squareSyzygyCurvatureRank h H := by
  have a := squareSyzygy_roots_split h H
  have b := squareSyzygy_curvature_rank h H
  omega

theorem squareSyzygy_exchange_change (h : G.IsSRGWith 99 14 1 2) :
    squareSyzygyBlockChange h univ ≤
      98 + finrank ℚ (M) + squareSyzygyCurvatureRank h univ := by
  rw [← squareSyzygy_fields_full h]
  exact squareSyzygy_exchange_fields h univ

theorem squareSyzygy_exchange_balance (h : G.IsSRGWith 99 14 1 2) :
    98 * finrank ℚ (M) + squareSyzygyBlockLoss h univ ≤
      49994 + squareSyzygyFreeFlat h + squareSyzygyCurvatureRank h univ := by
  have a := squareSyzygy_free_balance h
  have b := squareSyzygy_exchange_change h
  omega

theorem squareSyzygy_exchange_upper (h : G.IsSRGWith 99 14 1 2)
    (q : squareSyzygyFreeFlat h + squareSyzygyCurvatureRank h univ ≤
      4003 + squareSyzygyBlockLoss h univ) :
    finrank ℚ (M) ≤ 550 := by
  have a := squareSyzygy_exchange_balance h
  omega

theorem squareSyzygy_exchange_below (h : G.IsSRGWith 99 14 1 2) (p : H.card = 93)
    (q : finrank ℚ (squareSyzygyStationary h H) + squareSyzygyCurvatureRank h H ≤
      2913 + squareSyzygyBlockLoss h H) :
    finrank ℚ (M) < 450 := by
  have a := squareSyzygy_block_balance h H
  rw [p] at a
  have b := squareSyzygy_exchange_fields h H
  have c := squareSyzygy_fields_rank h H
  omega

end Conway99.Correspondence
