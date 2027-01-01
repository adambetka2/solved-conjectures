module

public import Conway99.SquareSyzygyLocalTest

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

local notation "Ω" => ({s // s ∈ squareSyzygyTriples G} → ℚ)
local notation "δ₀" => squareSyzygyExtend G
local notation "G₀" => squareSyzygyGradient G
local notation "Z₀" => squareSyzygySlice G
local notation "Σ₀" => squareSyzygySide G
local notation "C₀" => squareSyzygyWedges G
local notation "S₀" => squareSyzygyEdgeSums G
local notation "N₁" => squareSyzygyNormalized G univ
local notation "D₂" => squareSyzygyDual G univ
variable {g : ↥(squareSyzygyTriples G) → ℚ}

local notation "R₀" => squareSyzygyOutside G H
local notation "D₁" => squareSyzygyDual G H
local notation "N₀" => squareSyzygyNormalized G H

theorem squareSyzygy_outside_detection (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ D₁)
    (k : ∀ ⦃i j l⦄, G.Adj i j → G.Adj i l → G.Adj j l → (S₀) g i j = (S₀) g i l) :
    g ∈ LinearMap.ker (R₀) ↔ g ∈ LinearMap.ker (G₀) := by
  refine ⟨fun z => ?_,fun m => squareSyzygy_gradient_outside G H m⟩
  have t : g ∈ D₂ := by
    rw [squareSyzygy_differences h]
    intro i _
    by_cases q : i ∈ H
    · exact squareSyzygy_focus h p q
    change (G₀) g i ∈ M
    have d : (G₀) g i = 0 := by
      ext j l
      exact squareSyzygy_outside_zero h z _ _ _ (Or.inl q)
    rw [d]
    exact Submodule.zero_mem _
  apply squareSyzygy_local_test_flat h t _ k
  intro i j l a b
  exact squareSyzygy_outside_zero h z _ _ _ (Or.inr ⟨a,b⟩)

theorem squareSyzygy_outside_kernel (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    (squareSyzygyNormalized G H ⊓ LinearMap.ker (S₀)) ⊓
      LinearMap.ker (squareSyzygyOutside G H) = squareSyzygyFlat G := by
  rw [← squareSyzygy_flat_independent h H]
  apply le_antisymm
  · intro g p
    have t : g ∈ squareSyzygyDual G H := (squareSyzygy_differences h).mpr ((squareSyzygy_normalized h).mp p.1.1).1
    refine ⟨p.1.1,(squareSyzygy_outside_detection h t ?_).mp p.2⟩
    intro i j l _ _ _
    rw [LinearMap.mem_ker.mp p.1.2]
    rfl
  intro g p
  exact ⟨⟨p.1,squareSyzygy_flat_edge h p.2⟩,squareSyzygy_gradient_outside G H p.2⟩

theorem squareSyzygy_outside_rank (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    finrank ℚ (Submodule.map (squareSyzygyOutside G H)
      (squareSyzygyNormalized G H ⊓ LinearMap.ker (S₀))) = squareSyzygyMissing G H := by
  let L := squareSyzygyNormalized G H ⊓ LinearMap.ker (S₀)
  have f := restrict_rank L (squareSyzygyOutside G H)
  have z := restrict_rank L (G₀)
  have t : L ⊓ LinearMap.ker (G₀) = squareSyzygyFlat G := by
    rw [← squareSyzygy_flat_independent h H]
    exact (inf_assoc _ _ _).trans (congrArg (squareSyzygyNormalized G H ⊓ ·)
      (inf_eq_right.mpr (squareSyzygy_flat_edge h)))
  rw [t] at z
  have b : L ⊓ LinearMap.ker (squareSyzygyOutside G H) = squareSyzygyFlat G :=
    squareSyzygy_outside_kernel h H
  rw [b] at f
  exact Nat.add_right_cancel (f.trans z.symm)

theorem squareSyzygy_outside_balance (h : G.IsSRGWith 99 14 1 2) :
    99 * finrank ℚ (M) + squareSyzygyNullity G univ =
      49896 + finrank ℚ ((N₁).map (S₀)) +
        finrank ℚ (Submodule.map (squareSyzygyOutside G univ) ((N₁) ⊓ LinearMap.ker (S₀))) +
        finrank ℚ (squareSyzygyFlat G) := by
  rw [squareSyzygy_outside_rank h]
  exact squareSyzygy_edge_balance h

end Conway99.Correspondence
