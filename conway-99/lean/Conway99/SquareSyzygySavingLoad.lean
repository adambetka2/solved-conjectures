module

public import Conway99.SquareSyzygyTurnSaving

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

local notation "m₀" => squareSyzygyTurnCost G g t
local notation "d₀" => Diagonal.double

local notation "σ₀" => squareSyzygyTurnSaving G
local notation "s₀" => squareSyzygyRowSaving G g t
local notation "w₀" => squareSyzygyLevelWeight G g t (squareSyzygyTurnSaving G)
local notation "q₀" => squareSyzygyGridSize G g t

lemma squareSyzygy_single_cost (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (a : ((R₀) i).card < 12) :
    (m₀) i ≤ (n₀) i := by
  calc
    _ ≤ ∑ _ ∈ (R₀) i, (1:ℤ) := by
      refine sum_le_sum ?_
      rintro ⟨j,k⟩ b
      have s := squareSyzygy_root_pair.mp b
      have w : (τ₀) i j k ≠ 2 := fun w => (not_le_of_gt a) (s.double_twelve h p q w)
      have d := Diagonal.turn_bounds h s.1 k
      dsimp only
      omega
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one,squareSyzygyLoad]

theorem squareSyzygy_saving_load (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (i : V) :
    2 * (s₀) i ≤ (n₀) i * ((∑ j ∈ G.neighborFinset i, (n₀) j) - 3 * (n₀) i - 20) := by
  by_cases a : ((R₀) i).card < 8
  · have c := squareSyzygy_saving_small h p a
    refine le_trans (by omega : 2 * (s₀) i ≤ 0) ?_
    by_cases v : i ∈ (P₀)
    · exact mul_nonneg (Int.natCast_nonneg _) (by
        have l := squareSyzygy_load_minimum h p q v
        omega)
    rw [squareSyzygyLoad,squareSyzygy_empty_root v,card_empty,Nat.cast_zero,zero_mul]
  have e := squareSyzygy_repeated_load h p q (le_of_not_gt a)
  have l := squareSyzygy_share_total (t:=t) h p i
  have n : 8 ≤ (n₀) i := by unfold squareSyzygyLoad; omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_right n (by omega))
  by_cases b : ((R₀) i).card < 12
  · have d := squareSyzygy_single_cost h p q b
    have r := squareSyzygy_saving_simple (g:=g) (t:=t) h i
    omega
  have j : 12 ≤ (n₀) i := by unfold squareSyzygyLoad; omega
  have d := squareSyzygy_saving_combined (g:=g) (t:=t) h i
  omega

end Conway99.Correspondence
