module

public import Conway99.SquareSyzygyRepeatSum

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
local notation "P₀" => squareSyzygyLabels G g t
local notation "D₀" => SquareSyzygySingle G g t
variable {l w : V}
local notation "R₀" => squareSyzygyRootPairs G g t

local notation "r₀" => squareSyzygyRepeat G g t
local notation "d₀" => squareSyzygyShortfall G g t

lemma squareSyzygy_count_labels (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) (f : V → ℤ) :
    (∑ i, ((squareSyzygyRootPairs G g t i).card : ℤ) * f i) =
    ∑ i ∈ squareSyzygyLabels G g t, ((squareSyzygyRootPairs G g t i).card : ℤ) * f i := by
  symm
  apply sum_subset (subset_univ _)
  intro i _ m
  rw [squareSyzygy_empty_root m,card_empty,Nat.cast_zero,zero_mul]

lemma squareSyzygy_repeat_cost (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (m : i ∈ (P₀)) :
    (((R₀) i).card : ℤ) * (r₀) i + 8 ≤ 2 * (((R₀) i).card : ℤ) := by
  have a := squareSyzygy_root_four h p m
  rw [squareSyzygyRepeat]
  split <;> omega

lemma squareSyzygy_repeat_payment (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (m : i ∈ (P₀)) :
    8 * (d₀) i ≤ (((R₀) i).card : ℤ) * ((2 - (r₀) i) * (d₀) i) := by
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (le_max_right _ _)
  have a := squareSyzygy_root_four h p m
  rw [squareSyzygyRepeat]
  split <;> norm_num <;> omega

noncomputable def squareSyzygyOrderedSize (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (g : ↥(squareSyzygyTriples G) → ℚ) (t : ℚ) : ℤ :=
  ∑ i, ((squareSyzygyRootPairs G g t i).card : ℤ)

theorem squareSyzygy_repeat_charge (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : SquareSyzygyOffGrids G g t) :
    (∑ i ∈ (P₀), (d₀) i) + 8 * ((P₀).card : ℤ) ≤ 2 * squareSyzygyOrderedSize G g t := by
  have a := squareSyzygy_repeat_sum h p q
  rw [squareSyzygy_count_labels,squareSyzygy_count_labels] at a
  have b := sum_le_sum (s:=P₀) fun _ m => squareSyzygy_repeat_payment h p m
  have c := sum_le_sum (s:=P₀) fun _ m => squareSyzygy_repeat_cost h p m
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at c
  rw [← mul_sum] at b
  have u := squareSyzygy_count_labels g t (fun _ => 1)
  simp only [mul_one] at u
  rw [squareSyzygyOrderedSize,u]
  omega

end Conway99.Correspondence
