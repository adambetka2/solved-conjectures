module

public import Conway99.SquareSyzygyRepeatCharge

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

open TriangleForest
local notation "o₀" => squareSyzygyOrderedSize G g t
local notation "p₀" => (Finset.card (squareSyzygyLabels G g t) : ℤ)

lemma squareSyzygy_support_sum (h : G.IsSRGWith 99 14 1 2) (S : Finset V) :
    9 * (∑ i ∈ S, hit G S i) ≤ (S.card : ℤ) * (27 + S.card) := by
  have a : 0 ≤ ∑ i ∈ S, (projF G *ᵥ marker S) i := by
    rw [squareSyzygy_projection h]
    exact TriangleForest.dotProduct_self_nonneg _
  have l (i : V) (m : i ∈ S) :
      63 * (projF G *ᵥ marker S) i = 27 + (S.card : ℚ) - 9 * (hit G S i : ℚ) := by
    rw [squareSyzygy_indicator_apply,show marker S i = 1 from ite_eq_left m]
    ring
  have b := mul_nonneg (by norm_num : (0 : ℚ) ≤ 63) a
  rw [mul_sum,sum_congr rfl l,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    sub_nonneg] at b
  exact_mod_cast b

theorem squareSyzygy_support_debt (h : G.IsSRGWith 99 14 1 2) (g : ↥(squareSyzygyTriples G) → ℚ)
    (t : ℚ) :
    ((squareSyzygyLabels G g t).card : ℤ) * (45 - (squareSyzygyLabels G g t).card) ≤
      9 * ∑ i ∈ squareSyzygyLabels G g t, squareSyzygyShortfall G g t i := by
  have a := squareSyzygy_support_sum h (squareSyzygyLabels G g t)
  have b := sum_le_sum (s:=squareSyzygyLabels G g t) fun i _ =>
    (le_max_left (8 - hit G (squareSyzygyLabels G g t) i) (0 : ℤ))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at b
  unfold squareSyzygyShortfall
  linarith

theorem squareSyzygy_support_repeat (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (q : SquareSyzygyOffGrids G g t) :
    p₀ * (117 - p₀) ≤ 18 * o₀ := by
  have a := squareSyzygy_support_debt h g t
  have b := squareSyzygy_repeat_charge h p q
  linarith

theorem squareSyzygy_support_order (h : G.IsSRGWith 99 14 1 2)
    (p : g ∈ LinearMap.ker (G₀)) (g₀ : ℚ) :
    4 * ((squareSyzygyLabels G g g₀).card : ℤ) ≤ squareSyzygyOrderedSize G g g₀ := by
  have b := sum_le_sum (s:=squareSyzygyLabels G g g₀) fun _ m => squareSyzygy_root_four h p m
  rw [sum_const,smul_eq_mul] at b
  have u := squareSyzygy_count_labels g g₀ (fun _ => 1)
  simp only [mul_one] at u
  rw [squareSyzygyOrderedSize,u,mul_comm]
  exact_mod_cast b

end Conway99.Correspondence
