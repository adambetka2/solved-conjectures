module

public import Conway99.SquareSyzygyPositiveExterior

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
noncomputable def squareSyzygyRootDefect (h : G.IsSRGWith 99 14 1 2) :=
  finrank ℚ (LinearMap.ker (squareSyzygyRootSum h univ)) -
    finrank ℚ ↥((Submodule.map (squareSyzygyRootTable h) (LinearMap.ker (squareSyzygyRootSum h univ))) ⊓
      squareSyzygyPositiveSigns G)

theorem squareSyzygy_root_defect (h : G.IsSRGWith 99 14 1 2) :
    finrank ℚ (LinearMap.ker (squareSyzygyRootSum h univ)) = squareSyzygyRootDefect h + finrank ℚ ↥((Submodule.map (squareSyzygyRootTable h) (LinearMap.ker (squareSyzygyRootSum h univ))) ⊓ (𝓔)) := by
  have t := @restrict_rank ↥(squareSyzygyFields h univ) (Matrix V V ℚ) _ _ _ _ _
    (LinearMap.ker (squareSyzygyRootSum h univ)) (squareSyzygyRootTable h)
  have a := Submodule.finrank_mono (show (Submodule.map (squareSyzygyRootTable h) (LinearMap.ker (squareSyzygyRootSum h univ))) ⊓ (𝓔) ≤ (Submodule.map (squareSyzygyRootTable h) (LinearMap.ker (squareSyzygyRootSum h univ))) from inf_le_left)
  unfold squareSyzygyRootDefect
  omega

theorem squareSyzygy_recovery_defect (p : SquareSyzygyRootRecovery h) :
    squareSyzygyRootDefect h = 0 := by
  have a : (Submodule.map (squareSyzygyRootTable h) (LinearMap.ker (squareSyzygyRootSum h univ))) ≤ (𝓔) := by
    rintro _ ⟨Y,b,rfl⟩
    obtain ⟨u,v,_⟩ := p Y (LinearMap.mem_ker.mp b)
    exact squareSyzygy_positive_iff.mpr ⟨u,v⟩
  have c : (LinearMap.ker (squareSyzygyRootSum h univ)) ⊓ LinearMap.ker (squareSyzygyRootTable h) = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro Y ⟨u,v⟩
    rw [Submodule.mem_bot]
    exact (p Y (LinearMap.mem_ker.mp u)).2.2 (LinearMap.mem_ker.mp v)
  have t := @restrict_rank ↥(squareSyzygyFields h univ) (Matrix V V ℚ) _ _ _ _ _
    (LinearMap.ker (squareSyzygyRootSum h univ)) (squareSyzygyRootTable h)
  rw [c,finrank_bot] at t
  have z := squareSyzygy_root_defect h
  rw [inf_eq_left.mpr a] at z
  omega

theorem squareSyzygy_positive_change (h : G.IsSRGWith 99 14 1 2) (x : V) :
    squareSyzygyBlockChange h univ ≤
      438 + finrank ℚ ((𝓢) x) + squareSyzygyRootDefect h := by
  have a := squareSyzygy_roots_split h univ
  rw [squareSyzygy_fields_full h,squareSyzygy_root_defect h] at a
  have b := Submodule.finrank_mono (show (Submodule.map (squareSyzygyRootTable h) (LinearMap.ker (squareSyzygyRootSum h univ))) ⊓ (𝓔) ≤ (𝓔) from inf_le_right)
  have c := squareSyzygy_positive_anchor h x
  omega

theorem squareSyzygy_positive_weight (h : G.IsSRGWith 99 14 1 2) (x : V) :
    495 * finrank ℚ (M) + 5 * squareSyzygyBlockLoss h univ ≤ 271151 +
      4 * (Diagonal.grids G).card + 5 * (finrank ℚ ((𝓢) x) + squareSyzygyRootDefect h) := by
  have a := squareSyzygy_free_balance h
  have b := squareSyzygy_free_grid_bound h
  have c := squareSyzygy_positive_change h x
  omega

theorem squareSyzygy_positive_target (h : G.IsSRGWith 99 14 1 2)
    (a : finrank ℚ ((𝓢) x) + squareSyzygyRootDefect h ≤
      217 + squareSyzygyBlockLoss h univ) : finrank ℚ (M) ≤ 550 := by
  have r := squareSyzygy_positive_weight h x
  have u := grid_limit h
  omega

end Conway99.Correspondence
