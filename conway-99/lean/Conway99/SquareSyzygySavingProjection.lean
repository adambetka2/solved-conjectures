module

public import Conway99.SquareSyzygySavingLoad

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {i j k x y z u v a b : V} {H : Finset V}

open Diagonal Rigidity TriangleForest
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

local notation "m₀" => squareSyzygyTurnCost G g t
local notation "d₀" => Diagonal.double

local notation "σ₀" => squareSyzygyTurnSaving G
local notation "s₀" => squareSyzygyRowSaving G g t
local notation "w₀" => squareSyzygyLevelWeight G g t (squareSyzygyTurnSaving G)
local notation "q₀" => squareSyzygyGridSize G g t

theorem squareSyzygy_weighted_surplus (h : G.IsSRGWith 99 14 1 2) (w : V → ℤ) :
    9 * (∑ i, w i * ((∑ j ∈ G.neighborFinset i, w j) - 3 * w i - 20)) ≤
      (∑ i, w i) * ((∑ i, w i) - 180) := by
  let z : V → ℚ := fun i => w i
  have a : ((∑ i, w i) : ℚ) * (((∑ i, w i) : ℚ) - 180) -
      9 * (∑ i, (w i : ℚ) * (((∑ j ∈ G.neighborFinset i, w j : ℤ) : ℚ) - 3 * (w i : ℚ) - 20)) =
      63 * (z ⬝ᵥ (projF G *ᵥ z)) := by
    rw [sum_mul,mul_sum,← sum_sub_distrib,dotProduct,mul_sum]
    refine sum_congr rfl ?_
    intro i _
    change _ = 63 * ((w i : ℚ) * (projF G *ᵥ (fun j => (w j : ℚ))) i)
    rw [squareSyzygy_weighted_apply]
    push_cast
    ring
  have b := mul_nonneg (show (0:ℚ) ≤ 63 by norm_num) (squareSyzygy_weighted_nonneg h z)
  rw [← a,sub_nonneg] at b
  exact_mod_cast b

theorem squareSyzygy_saving_projection (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) :
    18 * (∑ i, (s₀) i) ≤ (o₀) * ((o₀) - 180) := by
  have v := sum_le_sum (s:=univ) fun i _ => squareSyzygy_saving_load h p q i
  rw [← mul_sum] at v
  have a := squareSyzygy_weighted_surplus h (n₀)
  change _ ≤ (o₀) * ((o₀) - 180) at a
  omega

end Conway99.Correspondence
