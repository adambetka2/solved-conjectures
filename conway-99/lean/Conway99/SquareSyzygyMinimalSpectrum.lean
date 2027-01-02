module

public import Conway99.SquareSyzygyMinimalTransfer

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
local notation "m₀" => squareSyzygyTurnCost G g t
local notation "W₀" => squareSyzygyOuterNodes G g t
variable {S T : Finset V}
open scoped Classical
local notation "M₀" => squareSyzygyMates G g t
local notation "B₁" => squareSyzygyMateMap G g t
local notation "A" => G.adjMatrix ℚ
local notation "J₁" => squareSyzygyMinimalTest G g t
local notation "N₁" => LinearMap.ker (J₁)
local notation "D₁" => squareSyzygyOutsideMap G
local notation "B₀" => squareSyzygyOuterGraph G g t
structure SquareSyzygyPartition (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) : Prop where
  size : H.card = 45
  degree : ∀ i, (G.neighborFinset i ∩ H).card = if i ∈ H then 8 else 5
  inside : 15 ≤ finrank ℚ (squareSyzygyInducedSpace G H 2)
  outside : 15 ≤ finrank ℚ (squareSyzygyInducedSpace G Hᶜ (-3))

theorem squareSyzygy_minimal_transfer (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180) :
    finrank ℚ ((N₁).map (D₁)) = finrank ℚ (N₁) := by
  have b : (N₁) ⊓ LinearMap.ker (D₁) = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro w m
    have d := LinearMap.mem_ker.mp m.2
    have a := squareSyzygy_minimal_center h p q e m.1
    change w = 0
    funext i
    have u := squareSyzygy_outside_shift h a i
    rw [d,Matrix.mulVec_zero,Pi.zero_apply] at u
    rw [Pi.zero_apply]
    linarith
  have y := restrict_rank (N₁) (D₁)
  rwa [b,finrank_bot,add_zero] at y

theorem squareSyzygy_minimal_spectrum (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (e : (o₀) = 180) :
    SquareSyzygyPartition G (P₀) where
  size := (squareSyzygy_minimal_partition h p q e).1
  degree := (squareSyzygy_minimal_partition h p q e).2
  inside := le_trans (squareSyzygy_minimal_rank h p q e)
    (Submodule.finrank_mono (squareSyzygy_minimal_inside h p q e))
  outside := by
    refine le_trans ?_ (Submodule.finrank_mono (squareSyzygy_minimal_outside h p q e))
    rw [squareSyzygy_minimal_transfer h p q e]
    exact squareSyzygy_minimal_rank h p q e

theorem squareSyzygy_partition_alternative (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (a : (P₀).Nonempty) :
    ((o₀) = 180 ∧ SquareSyzygyPartition G (P₀)) ∨ 192 ≤ (o₀) := by
  have b := squareSyzygy_outer_minimum h p q a
  by_cases e : (o₀) = 180
  · exact Or.inl ⟨e,squareSyzygy_minimal_spectrum h p q e⟩
  have d := squareSyzygy_outer_order h g t
  have w := (B₀).sum_degrees_eq_twice_card_edges
  have l : ∀ X, (B₀).degree X = 3 := fun i => by simpa using squareSyzygy_outer_degree h p i
  simp only [l,sum_const,card_univ,smul_eq_mul,Fintype.card_coe] at w
  right
  omega

end Conway99.Correspondence
