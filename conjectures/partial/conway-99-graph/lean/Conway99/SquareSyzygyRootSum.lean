module

public import Conway99.SquareSyzygyFields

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

noncomputable def squareSyzygyRootSum (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    ↥(squareSyzygyFields h H) →ₗ[ℚ] V → ℚ where
  toFun Y j := ∑ i : ↥H, (Y.val i).val i.val j
  map_add' X Y := by funext j; simp [Finset.sum_add_distrib]
  map_smul' c X := by funext j; simp [Finset.mul_sum]

lemma squareSyzygy_total_root (h : G.IsSRGWith 99 14 1 2) (H : Finset V)
    (Y : ↥(squareSyzygyFields h H)) : ∑ j, squareSyzygyRootSum h H Y j = 0 := by
  change (∑ j, ∑ i : ↥H, (Y.val i).val i.val j) = 0
  rw [sum_comm]
  exact sum_eq_zero fun i _ => squareSyzygy_mixed_total h (Y.val i).property _

theorem squareSyzygy_roots_rank (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    finrank ℚ (LinearMap.range (squareSyzygyRootSum h H)) ≤ 98 := by
  have a : LinearMap.range (squareSyzygyRootSum h H) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun p => ?_
    have t : (1 : V → ℚ) ∈ LinearMap.range (squareSyzygyRootSum h H) := p.symm ▸ Submodule.mem_top
    obtain ⟨Y,e⟩ := t
    have r := squareSyzygy_total_root h H Y
    rw [e] at r
    simp [h.card] at r
  have m := Submodule.finrank_lt_finrank_of_lt a
  rw [finrank_top,finrank_pi,h.card] at m
  omega

theorem squareSyzygy_roots_split (h : G.IsSRGWith 99 14 1 2) (H : Finset V) :
    finrank ℚ (squareSyzygyFields h H) ≤
      98 + finrank ℚ (LinearMap.ker (squareSyzygyRootSum h H)) := by
  have d := LinearMap.finrank_range_add_finrank_ker (K:=ℚ) (V:=↥(squareSyzygyFields h H)) (V₂:=V → ℚ) (squareSyzygyRootSum h H)
  exact d.symm.le.trans (Nat.add_le_add_right (squareSyzygy_roots_rank h H) _)

end Conway99.Correspondence
