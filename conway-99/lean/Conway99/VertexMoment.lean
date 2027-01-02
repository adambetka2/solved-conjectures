module

public import Conway99.PairMoment

@[expose] public section
set_option autoImplicit false

namespace Conway99.VertexMoment

open Finset Matrix Rigidity Transport PairMoment

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

def membership (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (Face G) V ℚ :=
  Matrix.of fun L x => (mark L.val x : ℚ)

def test (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :=
  incidence G * membership G

local notation "R" => (triangleSquare G)ᵀ * triangleSquare G
local notation "H" => membership G
local notation "A" => G.adjMatrix ℚ

lemma overlap (L M : Face G) :
    (H * Hᵀ) L M = (((L.val ∩ M.val).card : ℤ) : ℚ) := by
  simp only [Matrix.mul_apply,transpose_apply,membership,of_apply,← Int.cast_mul,
    ← Int.cast_sum,meet]

lemma contacts (L M : Face G) :
    (H * A * Hᵀ) L M = (mass G L.val M.val : ℚ) := by
  have t (x y : V) : A x y = (edge G x y : ℚ) := by
    simp [_root_.SimpleGraph.adjMatrix_apply,edge]
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply,transpose_apply,membership,of_apply,t,
    mul_comm (edge G _ _ : ℚ) (mark _ _ : ℚ),← Int.cast_mul,← Int.cast_sum,marks]
  rfl

lemma factor (h : G.IsSRGWith 99 14 1 2) (X : Matrix V V ℚ) :
    (X * (test G)ᵀ * test G).trace =
      ∑ L, ∑ M, (H * X * Hᵀ) L M * ((R) L M : ℚ) / 4 := by
  have s (L M : Face G) : (R) M L = (R) L M := by
    simp only [Matrix.mul_apply,transpose_apply,mul_comm]
  have e : (X * (test G)ᵀ * test G).trace = (H * X * Hᵀ * gram G).trace := by
    rw [test,transpose_mul,trace_mul_cycle']
    simp only [Matrix.mul_assoc,incidence_gram h]
  rw [e,Matrix.trace]
  refine sum_congr rfl fun L _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply]
  refine sum_congr rfl fun M _ => ?_
  simp only [gram,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,Int.coe_castRingHom,s L M]
  ring

lemma disjoint_contacts (m : ℤ) (lo : 0 ≤ m) (hi : m ≤ 3) :
    m * (2*m^2 - 2*m) =
      2 * (2*m^2 - 2*m) + 12 * (if m = 3 then 1 else 0) := by
  have t := separated_square m lo hi
  have e : (m - 3) * (if m = 3 then (1:ℤ) else 0) = 0 := by split <;> simp_all
  apply mul_left_cancel₀ (show 2*(m+1) ≠ 0 by omega)
  linear_combination t - 24 * e

lemma weighted_entries (h : G.IsSRGWith 99 14 1 2) (L M : Face G) :
    ((L.val ∩ M.val).card : ℤ) * (R) L M =
      16 * (L.val ∩ M.val).card + 384 * (if L = M then 1 else 0) ∧
    mass G L.val M.val * (R) L M =
      2 * (R) L M + 32 * (L.val ∩ M.val).card +
      480 * (if L = M then 1 else 0) +
      12 * (if (L.val,M.val) ∈ Diagonal.bases G then 1 else 0) := by
  simp only [trim_dot h,Diagonal.mem_bases,and_iff_right (triangle_face L),
    and_iff_right (triangle_face M)]
  by_cases n : L = M
  · subst M
    have c := (triangle_face L).card_eq
    have t : mass G L.val L.val = 6 := by
      rw [mass,sum_congr rfl fun _ m => PrismRank.inside L m,sum_const,c]; norm_num
    norm_num [c,t]
  by_cases d : Disjoint L.val M.val
  · have t := disjoint_contacts _ (mass_nonneg (G := G) L.val M.val) (PrismRank.mass_bound h d)
    simpa [n,d,disjoint_iff_inter_eq_empty.mp d] using t
  obtain ⟨s,t⟩ := joining h n d
  norm_num [n,d,s,t]

lemma vertex_totals (h : G.IsSRGWith 99 14 1 2) :
    (∑ L, ∑ M, ((L.val ∩ M.val).card : ℤ) * (R) L M) = 166320 ∧
    (∑ L, ∑ M, mass G L.val M.val * (R) L M) =
      532224 + 24 * ((Diagonal.prismPairs G).card : ℤ) := by
  have s (L : Face G) : ∑ M : Face G, ((L.val ∩ M.val).card : ℤ) = 21 := by
    simp_rw [← meet]
    rw [sum_comm]
    simp only [← mul_sum,Ternary.star h,← sum_mul,mark_sum,(triangle_face L).card_eq]
    norm_num
  simp only [(weighted_entries h _ _).1,(weighted_entries h _ _).2,sum_add_distrib,
    ← mul_sum,sum_ite_eq,mem_univ,↓reduceIte,gram_sum h,total_prism,s,sum_const,
    card_univ,face_count h,nsmul_eq_mul]
  constructor <;> ring

theorem vertex_trace (h : G.IsSRGWith 99 14 1 2) :
    ((test G)ᵀ * test G).trace = 20 * 2079 := by
  have t := factor h (1 : Matrix V V ℚ)
  rw [Matrix.one_mul,Matrix.mul_one] at t
  rw [t]
  simp only [overlap,← Int.cast_mul,← sum_div,← Int.cast_sum,
    (vertex_totals h).1]
  norm_num

theorem vertex_adjacency (h : G.IsSRGWith 99 14 1 2) :
    (G.adjMatrix ℚ * (test G)ᵀ * test G).trace =
      64 * 2079 + 6 * ((Diagonal.prismPairs G).card : ℚ) := by
  rw [factor h]
  simp only [contacts,← Int.cast_mul,← sum_div,← Int.cast_sum,(vertex_totals h).2]
  push_cast
  ring

end Conway99.VertexMoment
