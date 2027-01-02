module

public import Conway99.SquareSyzygyNegativeTriangle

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
local notation "𝓝₀" => negativeForms G
local notation "𝓐" => Matrix V V ℚ
local notation "𝓕" => eigenspaceF G
local notation "𝓝₁" => squareSyzygyFormZero G
local notation "𝓡" => squareSyzygyFormRow (V:=V)
local notation "𝓚" => squareSyzygyStarZero G
local notation "𝓝₂" => squareSyzygyEdgeZero G
local notation "𝓝₃" => squareSyzygyTripleZero G

theorem squareSyzygy_weight_star (h : G.IsSRGWith 99 14 1 2) (x : V)
    (r : V → ℚ) (d : finrank ℚ ((𝓚) x) + squareSyzygyWeightNullity h r ≤
      66 + squareSyzygyBlockLoss h univ) : finrank ℚ (M) ≤ 550 := by
  apply squareSyzygy_weight_limit h r
  have b := squareSyzygy_form_star h x
  omega

theorem squareSyzygy_weight_edge (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y)
    (r : V → ℚ) (d : finrank ℚ ((𝓝₂) x y) + squareSyzygyWeightNullity h r ≤
      42 + squareSyzygyBlockLoss h univ) : finrank ℚ (M) ≤ 550 := by
  apply squareSyzygy_weight_limit h r
  have b := squareSyzygy_form_second h e
  omega

theorem squareSyzygy_weight_triangle (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (f : G.Adj x z) (u : G.Adj y z)
    (r : V → ℚ) (d : finrank ℚ ((𝓝₃) x y z) + squareSyzygyWeightNullity h r ≤
      23 + squareSyzygyBlockLoss h univ) : finrank ℚ (M) ≤ 550 := by
  apply squareSyzygy_weight_limit h r
  have b := squareSyzygy_form_triangle h e f u
  omega

theorem squareSyzygy_weight_path (h : G.IsSRGWith 99 14 1 2)
    (e : G.Adj x y) (f : G.Adj x z)
    (r : V → ℚ) (d : finrank ℚ ((𝓝₃) x y z) + squareSyzygyWeightNullity h r ≤
      11 + squareSyzygyBlockLoss h univ) : finrank ℚ (M) ≤ 550 := by
  apply squareSyzygy_weight_limit h r
  have b := squareSyzygy_form_path h e f
  omega

theorem squareSyzygy_weight_local (h : G.IsSRGWith 99 14 1 2)
    (a : 551 ≤ finrank ℚ (M)) :
    ∃ r, SquareSyzygyWeightMax h r ∧
      (∀ x, 67 + squareSyzygyBlockLoss h univ ≤
        finrank ℚ ((𝓚) x) + squareSyzygyWeightNullity h r) ∧
      (∀ x y, G.Adj x y → 43 + squareSyzygyBlockLoss h univ ≤
        finrank ℚ ((𝓝₂) x y) + squareSyzygyWeightNullity h r) ∧
      (∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → 24 + squareSyzygyBlockLoss h univ ≤
        finrank ℚ ((𝓝₃) x y z) + squareSyzygyWeightNullity h r) ∧
      (∀ x y z, G.Adj x y → G.Adj x z → 12 + squareSyzygyBlockLoss h univ ≤
        finrank ℚ ((𝓝₃) x y z) + squareSyzygyWeightNullity h r) := by
  obtain ⟨r,p,b,_⟩ := squareSyzygy_weight_obstruction h a
  refine ⟨r,p,?_,?_,?_,?_⟩
  · intro x
    have d := squareSyzygy_form_star h x
    omega
  · intro x y e
    have d := squareSyzygy_form_second h e
    omega
  · intro x y z e f u
    have d := squareSyzygy_form_triangle h e f u
    omega
  intro x y z e f
  have d := squareSyzygy_form_path h e f
  omega

end Conway99.Correspondence
