module

public import Conway99.SquareSyzygyTurnBudget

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
variable {c d e f w l : V}

local notation "τ₀" => Diagonal.turn G
local notation "F₀" => SquareSyzygyOffGrids G g t

open scoped Classical
local notation "s₀" => squareSyzygyTurnRows G g t
noncomputable def squareSyzygyLoad (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) (r : V) : ℤ :=
  (squareSyzygyRootPairs G g t r).card

noncomputable def squareSyzygyTurnCost (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) (r : V) : ℤ :=
  ∑ z ∈ squareSyzygyRootPairs G g t r, Diagonal.turn G r z.1 z.2

local notation "n₀" => squareSyzygyLoad G g t
local notation "m₀" => squareSyzygyTurnCost G g t

theorem squareSyzygy_turn_ratio (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (i : V) :
    3 * (m₀) i ≤ 5 * (n₀) i := by
  unfold squareSyzygyLoad squareSyzygyTurnCost
  have b := squareSyzygy_turn_budget h p q i
  have c : ∑ z ∈ (R₀) i,
      (3 * (τ₀) i z.1 z.2 + if (τ₀) i z.1 z.2 = 1 then (2:ℤ) else 0) ≤
      ∑ z ∈ (R₀) i, ((5:ℤ) + if (τ₀) i z.1 z.2 = 2 then 1 else 0) := by
    refine sum_le_sum ?_
    rintro ⟨j,k⟩ a
    have d := Diagonal.turn_bounds h (squareSyzygy_root_pair.mp a).1 k
    dsimp only
    split_ifs <;> omega
  unfold squareSyzygyTurnRows at b
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at c
  omega

theorem squareSyzygy_turn_cost (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : (F₀)) (a : 8 ≤ ((R₀) i).card) :
    2 * (m₀) i + 20 ≤ 5 * (n₀) i := by
  unfold squareSyzygyLoad squareSyzygyTurnCost
  by_cases n : ((R₀) i).card < 12
  · have c : (∑ z ∈ (R₀) i, Diagonal.turn G i z.1 z.2) ≤ ∑ _ ∈ (R₀) i, (1:ℤ) := by
      refine sum_le_sum ?_
      rintro ⟨j,k⟩ b
      have s := squareSyzygy_root_pair.mp b
      have w : (τ₀) i j k ≠ 2 := fun w => (not_le_of_gt n) (s.double_twelve h p q w)
      have d := Diagonal.turn_bounds h s.1 k
      dsimp only
      omega
    rw [sum_const,nsmul_eq_mul] at c
    omega
  have b := squareSyzygy_turn_ratio h p q i
  unfold squareSyzygyTurnCost squareSyzygyLoad at b
  omega

end Conway99.Correspondence
