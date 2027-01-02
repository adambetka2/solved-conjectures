module

public import Conway99.SquareSyzygyClawPentagon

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
lemma squareSyzygy_projected_pair (S T : Finset V) :
    (v₀ S) ⬝ᵥ (v₀ T) = ∑ i ∈ T, ((v₀ S) i) := by
  let w := (χ₀) T
  have a : ∑ i ∈ T, ((v₀ S) i) = w ⬝ᵥ (v₀ S) := by
    change _ = ∑ i, (if i ∈ T then (1 : ℚ) else 0) * ((v₀ S) i)
    simp only [ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  have b : w ᵥ* (F₀) = (F₀) *ᵥ w := by rw [← Matrix.mulVec_transpose,projF_transpose]
  rw [a,dotProduct_comm]
  change ((F₀) *ᵥ w) ⬝ᵥ (v₀ S) = _
  rw [← b,← dotProduct_mulVec,mulVec_mulVec,projF_mul_self h]

include h in
lemma squareSyzygy_projected_norm (S : Finset V) :
    63 * ((v₀ S) ⬝ᵥ (v₀ S)) =
    (S.card : ℚ) ^ 2 + 27 * S.card - 9 * (∑ i ∈ S, hit G S i : ℤ) := by
  rw [squareSyzygy_projected_pair h,Finset.mul_sum]
  have a (i) (p : i ∈ S) : 63 * ((v₀ S) i) = S.card + 27 - 9 * (hit G S i : ℚ) := by
    rw [squareSyzygy_indicator_apply,show (χ₀) S i = 1 from ite_eq_left p]
    ring
  rw [sum_congr rfl a,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,Int.cast_sum]
  ring

include h in
lemma squareSyzygy_projected_cross (d : Disjoint S T) :
    63 * ((v₀ S) ⬝ᵥ (v₀ T)) =
    (S.card : ℚ) * T.card - 9 * (∑ i ∈ T, hit G S i : ℤ) := by
  rw [squareSyzygy_projected_pair h,Finset.mul_sum]
  have a (i) (p : i ∈ T) : 63 * ((v₀ S) i) = S.card - 9 * (hit G S i : ℚ) := by
    rw [squareSyzygy_indicator_apply,show (χ₀) S i = 0 from
      ite_eq_right (fun b => disjoint_left.mp d b p)]
    ring
  rw [sum_congr rfl a,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,Int.cast_sum]
  ring

end Conway99.Correspondence
