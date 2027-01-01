module

public import Conway99.SquareSyzygyWeightedRoots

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

local notation "𝓐" => Matrix V V ℚ
local notation "𝓩" => (Matrix V V ℚ ⧸ (squareSpace G ⊔ negativeImage G))
local notation "π₁" => (Submodule.mkQ (squareSpace G ⊔ negativeImage G))
variable {r s : V → ℚ}

theorem squareSyzygy_weight_rank (h : G.IsSRGWith 99 14 1 2) (r : V → ℚ) :
    finrank ℚ (LinearMap.range (squareSyzygyWeightTest h r)) + finrank ℚ (M) ≤
      1090 + finrank ℚ (negativeTests G) := by
  rw [← squareSyzygy_root_quotient h]
  apply Nat.add_le_add_right
  apply Submodule.finrank_mono
  rintro _ ⟨Y,rfl⟩
  exact ⟨_,(sign_proj h).map_mem (squareSyzygyWeightRows h r Y),rfl⟩

theorem squareSyzygy_weight_change (h : G.IsSRGWith 99 14 1 2) (r : V → ℚ) :
    squareSyzygyBlockChange h univ + finrank ℚ (M) ≤
      1090 + finrank ℚ (negativeTests G) + squareSyzygyWeightNullity h r := by
  have t := LinearMap.finrank_range_add_finrank_ker (K:=ℚ) (V:=↥(squareSyzygyFields h univ))
    (V₂:=Matrix V V ℚ ⧸ ((M) ⊔ (N))) (squareSyzygyWeightTest h r)
  have s := squareSyzygy_weight_rank h r
  rw [squareSyzygy_fields_full h] at t
  unfold squareSyzygyWeightNullity
  omega

theorem squareSyzygy_weight_bound (h : G.IsSRGWith 99 14 1 2) (r : V → ℚ) :
    500 * finrank ℚ (M) + 5 * squareSyzygyBlockLoss h univ ≤ 274411 +
      4 * (Diagonal.grids G).card + 5 *
        (finrank ℚ (negativeTests G) + squareSyzygyWeightNullity h r) := by
  have s := squareSyzygy_weight_change h r
  have t := squareSyzygy_free_balance h
  have u := squareSyzygy_free_grid_bound h
  omega

theorem squareSyzygy_weight_target (h : G.IsSRGWith 99 14 1 2) (r : V → ℚ)
    (q : 4 * (Diagonal.grids G).card +
      5 * (finrank ℚ (negativeTests G) + squareSyzygyWeightNullity h r) ≤
      1088 + 5 * squareSyzygyBlockLoss h univ) : finrank ℚ (M) ≤ 550 := by
  have v := squareSyzygy_weight_bound h r
  omega

theorem squareSyzygy_weight_limit (h : G.IsSRGWith 99 14 1 2) (r : V → ℚ)
    (q : finrank ℚ (negativeTests G) + squareSyzygyWeightNullity h r ≤
      116 + squareSyzygyBlockLoss h univ) : finrank ℚ (M) ≤ 550 := by
  have a := grid_limit h
  apply squareSyzygy_weight_target h r
  omega

end Conway99.Correspondence
