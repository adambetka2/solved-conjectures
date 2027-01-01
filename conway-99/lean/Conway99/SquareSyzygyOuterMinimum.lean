module

public import Conway99.SquareSyzygyLoadProjection

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity
local notation "G₀" => squareSyzygyGradient G
variable {g : ↥(squareSyzygyTriples G) → ℚ} {t : ℚ}


local notation "L₀" => SquareSyzygyLevel G g t
local notation "R₀" => squareSyzygyRootPairs G g t
local notation "o₀" => squareSyzygyOrderedSize G g t
local notation "P₀" => squareSyzygyLabels G g t
local notation "D₀" => SquareSyzygySingle G g t
local notation "Z₀" => squareSyzygySignature G
variable {r : SquareSyzygyAxis G i a b} {c d e f : ↥(exterior G i a b)}

local notation "τ₀" => Diagonal.turn G
local notation "F₀" => SquareSyzygyOffGrids G g t

local notation "n₀" => squareSyzygyLoad G g t
local notation "K₀" => squareSyzygyLinks G

open TriangleForest
local notation "π₀" => projF G

theorem squareSyzygy_outer_minimum (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (a : (P₀).Nonempty) :
    180 ≤ (o₀) := by
  refine squareSyzygy_weighted_bound h (n₀) 20 (fun i => Int.natCast_nonneg _) ?_ ?_
  · obtain ⟨i,m⟩ := a
    have v := squareSyzygy_root_four h p m
    exact ⟨i,by unfold squareSyzygyLoad; omega⟩
  intro i m
  have v : i ∈ (P₀) := by
    by_contra v
    rw [squareSyzygyLoad,squareSyzygy_empty_root v,card_empty] at m
    omega
  exact squareSyzygy_load_minimum h p q v

theorem squareSyzygy_outer_thirty (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀))
    (a : (squareSyzygyOuterNodes G g t).Nonempty) :
    30 ≤ (squareSyzygyOuterNodes G g t).card := by
  obtain ⟨S,m⟩ := a
  obtain ⟨i,j,k,z,_⟩ := squareSyzygy_mem_outer.mp m
  have l := squareSyzygy_outer_minimum h p q
    (show (P₀).Nonempty from ⟨i,squareSyzygy_label.mpr ⟨j,k,z⟩⟩)
  have f := squareSyzygy_outer_order h g t
  omega

theorem squareSyzygy_no_short (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) : squareSyzygyShortLevels h g = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro t m
  obtain ⟨_,_,u,_,i,j,k,z,_⟩ := squareSyzygy_short_repeated p m
  have q := (mem_filter.mp m).2.2.2.1
  exact (not_le_of_gt u) (squareSyzygy_outer_minimum h p q
    ⟨i,squareSyzygy_label.mpr ⟨j,k,z⟩⟩)

theorem squareSyzygy_excess_nonpos (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) : squareSyzygyExcess h g ≤ 0 := by
  have v := squareSyzygy_excess_short h p
  rw [squareSyzygy_no_short h p,card_empty] at v
  omega

end Conway99.Correspondence
