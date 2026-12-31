module

public import Conway99.KernelRows

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z u v : V}

local notation "A" => G.adjMatrix ℚ

theorem set_excess (h : G.IsSRGWith 99 14 1 2) (y : V → ℚ) (b : ∀ z, y z * y z = y z) :
    ∑ z, ((A *ᵥ y) z - 1 - 3 * y z) * ((A *ᵥ y) z - 2 - 3 * y z) =
      2 * (∑ z, y z) ^ 2 - 12 * ∑ z, y z + 198 - 7 * ∑ z, y z * (A *ᵥ y) z := by
  have q : y ⬝ᵥ y = ∑ z, y z := sum_congr rfl fun z _ => b z
  have j : y ⬝ᵥ (onesMatrix V *ᵥ y) = (∑ z, y z) ^ 2 := by
    have o : onesMatrix V *ᵥ y = fun _ => ∑ z, y z := by
      funext x; simp [mulVec,dotProduct,onesMatrix]
    rw [o]
    simp only [dotProduct,← sum_mul,sq]
  have a : (A *ᵥ y) ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ ((A * A) *ᵥ y) := by
    rw [← mulVec_mulVec,dotProduct_mulVec,← Matrix.mulVec_transpose,
      TriangleForest.adjMatrix_transpose,dotProduct_comm]
  have r : ∑ x, (A *ᵥ y) x = 14 * ∑ x, y x := by
    simp only [_root_.SimpleGraph.adjMatrix_mulVec_apply]
    rw [sum_comm' (t' := univ) (s' := fun u => G.neighborFinset u)
      (by intro a b; simp [_root_.SimpleGraph.adj_comm]),mul_sum]
    exact sum_congr rfl fun x _ => by
      rw [sum_const,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular.degree_eq x,
        nsmul_eq_mul]
      norm_num
  have n : ∑ _x : V, (1 : ℚ) = 99 := by
    rw [sum_const,card_univ,h.card]; norm_num
  have e : (∑ z, ((A *ᵥ y) z - 1 - 3 * y z) * ((A *ᵥ y) z - 2 - 3 * y z)) =
      (A *ᵥ y) ⬝ᵥ (A *ᵥ y) - 3 * ∑ z, (A *ᵥ y) z - 6 * ∑ z, y z * (A *ᵥ y) z +
        2 * ∑ _x : V, (1 : ℚ) + 18 * ∑ z, y z := by
    simp only [dotProduct,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by linear_combination 9 * b x
  rw [e,a,adjMatrix_sq_rat h,add_mulVec,sub_mulVec,smul_mulVec,one_mulVec,smul_mulVec,
    dotProduct_add,dotProduct_sub,dotProduct_smul,dotProduct_smul,q,j,r,n]
  simp only [smul_eq_mul,dotProduct]
  ring

omit [Fintype V] [DecidableEq V] in
lemma adj_int (x y : V) : ∃ n : ℤ, A x y = n := by
  rw [_root_.SimpleGraph.adjMatrix_apply]
  split
  · exact ⟨1,by norm_num⟩
  exact ⟨0,by norm_num⟩

lemma int_consecutive (n : ℤ) : 0 ≤ ((n : ℚ) - 1) * ((n : ℚ) - 2) := by
  have t : 0 ≤ (n - 1) * (n - 2) := by
    rcases le_or_gt n 1 with i|i
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact mul_nonneg (by omega) (by omega)
  exact_mod_cast t

theorem dense_excess {ι : Type*} [Fintype ι] [DecidableEq ι] (h : G.IsSRGWith 99 14 1 2)
    (q : ι → V) (i : Function.Injective q) :
    (∑ s, ((∑ r, A (q s) (q r)) ^ 2 - 2 * ∑ r, A (q s) (q r) + 20)) ≤
      2 * (Fintype.card ι : ℚ) ^ 2 - 12 * Fintype.card ι + 198 := by
  let y (z : V) : ℚ := ∑ s, if q s = z then 1 else 0
  have f (g : V → ℚ) : ∑ z, y z * g z = ∑ s, g (q s) := by
    simp only [y,sum_mul]
    rw [sum_comm]
    simp
  have o (s : ι) : y (q s) = 1 := by simp [y,i.eq_iff,filter_eq']
  have b (z : V) : y z = 0 ∨ ∃ s, q s = z := by
    by_cases e : ∃ s, q s = z
    · exact .inr e
    exact .inl (sum_eq_zero fun s _ => ite_eq_right fun t => e ⟨s,t⟩)
  have a (z : V) : (A *ᵥ y) z = ∑ r, A z (q r) := by
    rw [← f (A z)]
    exact sum_congr rfl fun u _ => mul_comm _ _
  have t (z : V) : ∃ n : ℤ, ∑ r, A z (q r) = n := by
    choose k e using fun r => adj_int (G := G) z (q r)
    exact ⟨∑ r, k r,by rw [Int.cast_sum]; exact sum_congr rfl fun r _ => e r⟩
  have m := set_excess h y fun z => by
    rcases b z with e|⟨s,e⟩
    · rw [e,mul_zero]
    rw [← e,o,mul_one]
  have c : ∑ z, y z = Fintype.card ι := by
    have g := f 1
    simpa using g
  rw [c,f] at m
  have l : ∑ s, ((∑ r, A (q s) (q r)) - 4) * ((∑ r, A (q s) (q r)) - 5) ≤
      ∑ z, ((A *ᵥ y) z - 1 - 3 * y z) * ((A *ᵥ y) z - 2 - 3 * y z) := by
    rw [← f fun z => ((∑ r, A z (q r)) - 4) * ((∑ r, A z (q r)) - 5)]
    refine sum_le_sum fun z _ => ?_
    rw [a]
    obtain ⟨n,k⟩ := t z
    rcases b z with e|⟨s,e⟩
    · rw [e,k,zero_mul]
      linarith [int_consecutive n]
    rw [← e,o]
    exact le_of_eq (by ring)
  rw [m] at l
  simp only [a] at l
  have d : (∑ s, ((∑ r, A (q s) (q r)) ^ 2 - 2 * ∑ r, A (q s) (q r) + 20)) =
      ∑ s, ((∑ r, A (q s) (q r)) - 4) * ((∑ r, A (q s) (q r)) - 5) +
        7 * ∑ s, ∑ r, A (q s) (q r) := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun s _ => by ring
  rw [d]
  linarith

theorem set_edges (h : G.IsSRGWith 99 14 1 2) (S : Finset V) :
    7 * (∑ x ∈ S, (#(G.neighborFinset x ∩ S) : ℚ)) ≤ 2 * (#S : ℚ) ^ 2 - 12 * #S + 198 := by
  have t := set_excess h (marker S) (marker_sq S)
  have a (x : V) : (A *ᵥ marker S) x = #(G.neighborFinset x ∩ S) := by
    rw [_root_.SimpleGraph.adjMatrix_mulVec_apply]
    simp [marker]
  have c : ∑ x, marker S x = #S := by simp [marker]
  have e : ∑ z, marker S z * (A *ᵥ marker S) z = ∑ x ∈ S, (#(G.neighborFinset x ∩ S) : ℚ) := by
    simp [a,marker,ite_mul]
  have n : 0 ≤ ∑ z, ((A *ᵥ marker S) z - 1 - 3 * marker S z) *
      ((A *ᵥ marker S) z - 2 - 3 * marker S z) := by
    refine sum_nonneg fun z _ => ?_
    rw [a]
    rcases marker_cases S z with w|w <;> rw [w]
    · have k := int_consecutive #(G.neighborFinset z ∩ S)
      push_cast at k
      linarith
    · have k := int_consecutive (#(G.neighborFinset z ∩ S) - 3 : ℤ)
      push_cast at k
      linarith
  rw [t,c,e] at n
  linarith

end Conway99.Correspondence
