module

public import Conway99.SquareSyzygyUnusedNeighbors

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

variable {U : Finset V}

include h in
lemma squareSyzygy_projected_weak (S : Finset V) :
    63 * ((v₀ S) ⬝ᵥ (v₀ S)) ≤ (S.card : ℚ)^2 + 27 * S.card := by
  rw [squareSyzygy_projected_norm h]
  have z : (0 : ℤ) ≤ ∑ i ∈ S, hit G S i := sum_nonneg fun _ _ => hit_nonneg _ _
  have v : (0:ℚ) ≤ ((∑ i ∈ S, hit G S i : ℤ) : ℚ) := by exact_mod_cast z
  linarith

include h in
lemma squareSyzygy_projected_dense (a : ∀ i ∈ S, 3 ≤ hit G S i) :
    63 * ((v₀ S) ⬝ᵥ (v₀ S)) ≤ (S.card : ℚ)^2 := by
  rw [squareSyzygy_projected_norm h]
  have u := sum_le_sum (s:=S) a
  rw [sum_const,nsmul_eq_mul] at u
  have v : (S.card : ℚ) * 3 ≤ ((∑ i ∈ S, hit G S i : ℤ) : ℚ) := by exact_mod_cast u
  linarith

include h in
lemma squareSyzygy_projected_bridge (d : Disjoint S T) {b : ℤ}
    (a : b ≤ ∑ i ∈ T, hit G S i) :
    63 * ((v₀ S) ⬝ᵥ (v₀ T)) ≤ (S.card : ℚ) * T.card - 9 * b := by
  rw [squareSyzygy_projected_cross h d]
  have v : (b:ℚ) ≤ ((∑ i ∈ T, hit G S i : ℤ) : ℚ) := by exact_mod_cast a
  linarith

include h in
theorem squareSyzygy_sixteen_estimate (v : S.card = 16) (a : ∀ i ∈ S, 3 ≤ hit G S i)
    (d : Disjoint S T) :
    (T.card = 3 → ∑ i ∈ T, hit G S i ≤ 22) ∧ (T.card = 5 → ∑ i ∈ T, hit G S i ≤ 31) := by
  have q := squareSyzygy_projected_cauchy (v₀ S) (v₀ T)
  have w := mul_le_mul (squareSyzygy_projected_dense h a) (squareSyzygy_projected_weak h T)
    (mul_nonneg (by norm_num) (TriangleForest.dotProduct_self_nonneg _)) (sq_nonneg _)
  have u := q.trans w
  rw [v] at u
  constructor
  · intro l
    by_contra! p
    have r := squareSyzygy_projected_bridge h d (show 23 ≤ ∑ i ∈ T, hit G S i by omega)
    rw [l] at u
    rw [l,v] at r
    norm_num at u r
    nlinarith
  intro l
  by_contra! p
  have r := squareSyzygy_projected_bridge h d (show 32 ≤ ∑ i ∈ T, hit G S i by omega)
  rw [l] at u
  rw [l,v] at r
  norm_num at u r
  nlinarith

end Conway99.Correspondence
