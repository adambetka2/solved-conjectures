module

public import Conway99.SquareSyzygyFlat

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

local notation "M" => squareSpace G
local notation "m₀" => finrank ℚ (squareSpace G)
local notation "Q" => signs G
local notation "U" => modeImage G

variable {P : Submodule ℚ (Matrix V V ℚ)}
local notation "T" => squareSyzygyTriples G
local notation "L" => squareSyzygyAt H P
local notation "B" => squareSyzygyMap G H P
local notation "B₁" => squareSyzygyMap G H (U)
local notation "B₂" => squareSyzygyMap G H (Q)

variable {X : ↥H → P}

local notation "τ" => squareSyzygyTerm H P

open Diagonal
local notation "A" => G.adjMatrix ℚ
local notation "e₀" => squareSyzygyNullity G H
local notation "c₀" => squareSyzygyCorank G H
local notation "e₁" => squareSyzygyNullity G univ
local notation "c₁" => squareSyzygyCorank G univ

variable {C : Corners G}

local notation "π₀" => signProjection G
local notation "Σ₀" => squareSyzygySide G

variable {W : Matrix V V ℚ}

local notation "L₁" => squareSyzygyAt H (U)

local notation "Ω" => ({s // s ∈ squareSyzygyTriples G} → ℚ)

local notation "D₁" => squareSyzygyDual G H
local notation "Z₀" => squareSyzygySlice G
local notation "δ₀" => squareSyzygyExtend G

local notation "J₀" => symSpace V ⊓ LinearMap.ker (Matrix.diagLinearMap V ℚ ℚ)

local notation "E₀" => closeSpace G ⊓ LinearMap.ker (Matrix.diagLinearMap V ℚ ℚ)
local notation "ω₀" => squareSyzygyWeight G
local notation "O" => squareSyzygyObservation G univ (fun _ => 1)

local notation "N₀" => squareSyzygyNormalized G H
local notation "N₁" => squareSyzygyNormalized G univ
local notation "D₂" => squareSyzygyDual G univ
local notation "Y₀" => fun i g => signProjection G (squareSyzygySlice G i g)

local notation "C₀" => squareSyzygyWedges G

local notation "S₀" => squareSyzygyEdgeSums G

local notation "G₀" => squareSyzygyGradient G
local notation "F₀" => squareSyzygyFlat G
local notation "b₀" => finrank ℚ (squareSyzygyFlat G)

noncomputable def squareSyzygyMissing (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) :=
  finrank ℚ (Submodule.map (squareSyzygyGradient G)
    (squareSyzygyNormalized G H ⊓ LinearMap.ker (squareSyzygyEdgeSums G)))

local notation "u₀" => squareSyzygyMissing G H
local notation "u₁" => squareSyzygyMissing G univ

theorem squareSyzygy_edge_split (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    squareSyzygyRemainder G H =
      finrank ℚ ((squareSyzygyNormalized G H).map (S₀)) + (squareSyzygyMissing G H + b₀) := by
  let L₀ := squareSyzygyNormalized G H
  have t := restrict_rank L₀ (S₀)
  have f := restrict_rank (L₀ ⊓ LinearMap.ker (S₀)) (G₀)
  have e : L₀ ⊓ LinearMap.ker (S₀) ⊓ LinearMap.ker (G₀) = F₀ := by
    rw [inf_assoc,inf_eq_right.mpr (squareSyzygy_flat_edge h)]
    exact squareSyzygy_flat_independent h H
  rw [e] at f
  exact (squareSyzygy_normalized_dimension h H).symm.trans
    (t.symm.trans (congrArg (_ + ·) f.symm))

theorem squareSyzygy_edge_balance (h : G.IsSRGWith 99 14 1 2) :
    99 * m₀ + e₁ = 49896 + finrank ℚ ((N₁).map (S₀)) + u₁ + b₀ := by
  rw [squareSyzygy_remainder h,squareSyzygy_edge_split h]
  omega

theorem squareSyzygy_edge_upper (h : G.IsSRGWith 99 14 1 2)
    (p : b₀ + u₁ ≤ 3960 + e₁) : m₀ ≤ 550 := by
  have t := squareSyzygy_edge_balance h
  have a := squareSyzygy_edge_cost h
  omega

theorem squareSyzygy_edge_lower (h : G.IsSRGWith 99 14 1 2)
    (p : e₁ ≤ 5444 + b₀ + u₁) : 450 ≤ m₀ := by
  have t := squareSyzygy_edge_balance h
  omega

theorem squareSyzygy_edge_below (h : G.IsSRGWith 99 14 1 2) (a : H.card = 95)
    (p : b₀ + u₀ ≤ 476 + e₀) : m₀ < 450 := by
  apply (squareSyzygy_below h a).mpr
  have t : (N₀).map (S₀) ≤ (E₀) := by
    rintro _ ⟨g,_,rfl⟩
    exact squareSyzygy_edge_mem g
  have v := Submodule.finrank_mono t
  rw [squareSyzygy_edge_dimension h] at v
  rw [squareSyzygy_edge_split h]
  omega

end Conway99.Correspondence
