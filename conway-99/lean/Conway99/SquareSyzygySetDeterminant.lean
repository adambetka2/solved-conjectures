module

public import Conway99.SquareSyzygySetPairing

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

omit [DecidableEq V] in
lemma squareSyzygy_projected_cauchy (u v : V → ℚ) :
    (63 * (u ⬝ᵥ v)) ^ 2 ≤ 63 * (u ⬝ᵥ u) * (63 * (v ⬝ᵥ v)) := by
  by_cases a : (u ⬝ᵥ u) = 0
  · rw [TriangleForest.eq_zero_of_dotProduct_self_eq_zero a]
    simp
  have b := lt_of_le_of_ne (TriangleForest.dotProduct_self_nonneg u) (Ne.symm a)
  have d := TriangleForest.dotProduct_self_nonneg ((u ⬝ᵥ u) • v + (-(u ⬝ᵥ v)) • u)
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm v u] at d
  apply le_of_mul_le_mul_left _ b
  linarith

include h in
theorem squareSyzygy_set_determinant (d : Disjoint S T) :
    ((S.card : ℤ) * T.card - 9 * (∑ i ∈ T, hit G S i)) ^ 2 ≤
      ((S.card : ℤ) ^ 2 + 27 * S.card - 9 * (∑ i ∈ S, hit G S i)) *
      ((T.card : ℤ) ^ 2 + 27 * T.card - 9 * (∑ i ∈ T, hit G T i)) := by
  have q := squareSyzygy_projected_cauchy (v₀ S) (v₀ T)
  rw [squareSyzygy_projected_cross h d,squareSyzygy_projected_norm h S,
    squareSyzygy_projected_norm h T] at q
  exact_mod_cast q

include h in
lemma squareSyzygy_set_nonnegative (S : Finset V) :
    0 ≤ (S.card : ℤ) ^ 2 + 27 * S.card - 9 * (∑ i ∈ S, hit G S i) := by
  have q := mul_nonneg (show (0:ℚ) ≤ 63 by norm_num) (TriangleForest.dotProduct_self_nonneg (v₀ S))
  rw [squareSyzygy_projected_norm h S] at q
  exact_mod_cast q

end Conway99.Correspondence
