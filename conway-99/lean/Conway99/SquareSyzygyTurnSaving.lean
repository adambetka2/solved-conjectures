module

public import Conway99.SquareSyzygyBoundaryRank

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

def squareSyzygyTurnSaving (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (i j k : V) : ℤ :=
  2 * Diagonal.turn G i j k - 5 * Diagonal.double (Diagonal.turn G i j k) -
    2 * Diagonal.double (Diagonal.turn G j i k)

noncomputable def squareSyzygyRowSaving (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) (i : V) : ℤ :=
  ∑ z ∈ squareSyzygyRootPairs G g t i, squareSyzygyTurnSaving G i z.1 z.2

local notation "σ₀" => squareSyzygyTurnSaving G
local notation "s₀" => squareSyzygyRowSaving G g t

lemma SquareSyzygyLevel.saving_upper (h : G.IsSRGWith 99 14 1 2)
    (s : (L₀) i j k) : (σ₀) i j k + 5 * squareSyzygyClosed G i j k ≤ 2 := by
  have v := Diagonal.turn_bounds h s.1 k
  unfold squareSyzygyTurnSaving squareSyzygyClosed Diagonal.closed Diagonal.double
  split_ifs <;> omega

lemma squareSyzygy_saving_simple (h : G.IsSRGWith 99 14 1 2) (i : V) :
    (s₀) i ≤ 2 * (n₀) i := by
  calc
    _ ≤ ∑ _ ∈ (R₀) i, (2:ℤ) := by
      refine sum_le_sum ?_
      rintro ⟨j,k⟩ a
      have q := (squareSyzygy_root_pair.mp a).saving_upper h
      unfold squareSyzygyClosed Diagonal.closed at q
      dsimp only
      split at q <;> omega
    _ = _ := by rw [sum_const,nsmul_eq_mul,squareSyzygyLoad,mul_comm]

lemma squareSyzygy_saving_combined (h : G.IsSRGWith 99 14 1 2) (i : V) :
    (s₀) i + 3 * (m₀) i ≤ 5 * (n₀) i := by
  unfold squareSyzygyRowSaving squareSyzygyTurnCost squareSyzygyLoad
  rw [mul_sum,← sum_add_distrib]
  calc
    _ ≤ ∑ _ ∈ (R₀) i, (5:ℤ) := by
      refine sum_le_sum ?_
      rintro ⟨j,k⟩ a
      have q := Diagonal.turn_bounds h (squareSyzygy_root_pair.mp a).1 k
      dsimp only
      unfold squareSyzygyTurnSaving Diagonal.double
      split_ifs <;> omega
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

theorem squareSyzygy_saving_small (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (a : ((R₀) i).card < 8) :
    (s₀) i ≤ 0 := by
  refine sum_nonpos ?_
  rintro ⟨j,k⟩ m
  have z := squareSyzygy_root_pair.mp m
  have q := Diagonal.turn_bounds h z.1 k
  dsimp only
  unfold squareSyzygyTurnSaving Diagonal.double
  by_cases v : 0 < (τ₀) i j k
  · have l := (z.forced_turns h p (z.root_single h p a) v).1
    split_ifs <;> omega
  split_ifs <;> omega

end Conway99.Correspondence
