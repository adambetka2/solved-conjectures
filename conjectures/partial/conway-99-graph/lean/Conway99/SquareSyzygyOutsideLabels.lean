module

public import Conway99.SquareSyzygySetDeterminant

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

open Diagonal Rigidity TriangleForest
variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V}
local notation "F₀" => projF G
local notation "χ₀" => marker
local notation "v₀" S => (F₀) *ᵥ (χ₀) S
variable (h : G.IsSRGWith 99 14 1 2)

include h in
theorem squareSyzygy_set_fringe (d : Disjoint S T) (v : T.Nonempty) :
    8 * (18 - (S.card : ℤ)) * T.card +
      (27 + (T.card : ℤ)) * ((∑ i ∈ S, hit G S i) - 3 * (S.card : ℤ)) +
      2 * (36 - (S.card : ℤ)) * ((∑ i ∈ T, hit G S i) - 4 * (T.card : ℤ)) ≤
    3 * (S.card : ℤ) ^ 2 := by
  have b := squareSyzygy_set_determinant h d
  have t := mul_nonneg (squareSyzygy_set_nonnegative h S)
    (show (0:ℤ) ≤ ∑ i ∈ T, hit G T i from sum_nonneg fun i _ => hit_nonneg _ i)
  have w := sq_nonneg ((∑ i ∈ T, hit G S i) - 4 * (T.card : ℤ))
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < T.card by exact_mod_cast card_pos.mpr v)
  linarith only [b,t,w]

include h in
theorem squareSyzygy_outside_labels (d : Disjoint S T)
    (a : ∀ i ∈ S, 3 ≤ hit G S i) (b : ∀ i ∈ T, 4 ≤ hit G S i) :
    8 * (18 - (S.card : ℤ)) * T.card ≤ 3 * (S.card : ℤ) ^ 2 := by
  rcases eq_empty_or_nonempty T with e|e
  · rw [e,card_empty]; simp
  by_cases s : (S.card : ℤ) ≤ 36
  · have u := sum_le_sum (s:=S) a
    have v := sum_le_sum (s:=T) b
    rw [sum_const,nsmul_eq_mul,mul_comm] at u v
    have z := mul_nonneg (show (0:ℤ) ≤ 27 + (T.card : ℤ) by positivity) (sub_nonneg.mpr u)
    have w := mul_nonneg (sub_nonneg.mpr s) (sub_nonneg.mpr v)
    linarith only [squareSyzygy_set_fringe h d e,z,w]
  have z := mul_nonpos_of_nonpos_of_nonneg (show 8 * (18 - (S.card : ℤ)) ≤ 0 by omega)
    (show (0:ℤ) ≤ T.card by positivity)
  exact z.trans (by positivity)

end Conway99.Correspondence
