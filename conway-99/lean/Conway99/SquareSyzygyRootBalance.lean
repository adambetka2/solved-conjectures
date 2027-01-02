module

public import Conway99.SquareSyzygyRootQuotient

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
local notation "U" => modeImage G
local notation "N" => negativeImage G
local notation "D" => signs G
local notation "π₀" => signProjection G
local notation "𝓧" => squareSyzygyFields h univ

theorem squareSyzygy_root_change (h : G.IsSRGWith 99 14 1 2) :
    squareSyzygyBlockChange h univ + finrank ℚ (M) ≤
      1090 + finrank ℚ (negativeTests G) + squareSyzygyRootNullity h := by
  have t := LinearMap.finrank_range_add_finrank_ker (K:=ℚ) (V:=↥(squareSyzygyFields h univ))
    (V₂:=Matrix V V ℚ ⧸ ((M) ⊔ (N))) (squareSyzygyRootTest h)
  have s := squareSyzygy_root_rank h
  rw [squareSyzygy_fields_full h] at t
  unfold squareSyzygyRootNullity
  omega

theorem squareSyzygy_root_grid_bound (h : G.IsSRGWith 99 14 1 2) :
    500 * finrank ℚ (M) + 5 * squareSyzygyBlockLoss h univ ≤ 274411 +
      4 * (Diagonal.grids G).card + 5 * (finrank ℚ (negativeTests G) + squareSyzygyRootNullity h) := by
  have s := squareSyzygy_root_change h
  have t := squareSyzygy_free_balance h
  have u := squareSyzygy_free_grid_bound h
  omega

theorem squareSyzygy_root_balance (h : G.IsSRGWith 99 14 1 2) :
    100 * finrank ℚ (M) + squareSyzygyBlockLoss h univ ≤
      54983 + finrank ℚ (negativeTests G) + squareSyzygyRootNullity h := by
  have s := squareSyzygy_root_change h
  have t := squareSyzygy_load_change h
  omega

theorem squareSyzygy_root_grid_target (h : G.IsSRGWith 99 14 1 2)
    (q : 4 * (Diagonal.grids G).card + 5 * (finrank ℚ (negativeTests G) + squareSyzygyRootNullity h)
      ≤ 1088 + 5 * squareSyzygyBlockLoss h univ) : finrank ℚ (M) ≤ 550 := by
  have v := squareSyzygy_root_grid_bound h
  omega

theorem squareSyzygy_root_target (h : G.IsSRGWith 99 14 1 2)
    (q : finrank ℚ (negativeTests G) + squareSyzygyRootNullity h ≤
      116 + squareSyzygyBlockLoss h univ) : finrank ℚ (M) ≤ 550 := by
  have v := squareSyzygy_root_balance h
  omega

end Conway99.Correspondence
