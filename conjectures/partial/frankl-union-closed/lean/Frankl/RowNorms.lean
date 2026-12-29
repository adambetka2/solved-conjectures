module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

open Finset Matrix

namespace Frankl

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem row_nonneg (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  sum_nonneg fun _ _ => mul_self_nonneg _

omit [DecidableEq ι] in
theorem row_subtract (u v : ι → ℝ) :
    ∃ c : ℝ, (u + c • v) ⬝ᵥ v = 0 ∧
      (u + c • v) ⬝ᵥ (u + c • v) ≤ u ⬝ᵥ u := by
  by_cases hv : v ⬝ᵥ v = 0
  · rw [dotProduct_self_eq_zero] at hv
    exact ⟨0, by simp [hv]⟩
  let c := -(u ⬝ᵥ v) / (v ⬝ᵥ v)
  have he : c * (v ⬝ᵥ v) = -(u ⬝ᵥ v) := div_mul_cancel₀ _ hv
  have hz : (u + c • v) ⬝ᵥ v = 0 := by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, he, add_neg_cancel]
  refine ⟨c, hz, ?_⟩
  rw [dotProduct_add, dotProduct_smul, hz, smul_zero, add_zero, add_dotProduct, smul_dotProduct,
    smul_eq_mul, dotProduct_comm v u, add_le_iff_nonpos_right]
  calc
    c * (u ⬝ᵥ v) = -(c * (c * (v ⬝ᵥ v))) := by rw [he, mul_neg, neg_neg]
    _ ≤ 0 := neg_nonpos.mpr (by rw [← mul_assoc]; exact mul_nonneg (mul_self_nonneg _) (row_nonneg _))

def RowsOrthogonal (A : Matrix ι ι ℝ) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → A i ⬝ᵥ A j = 0

theorem row_project (A : Matrix ι ι ℝ) (i : ι) (s : Finset ι)
    (hi : i ∉ s) (h : RowsOrthogonal A s) :
    ∃ B : Matrix ι ι ℝ, B.det = A.det ∧ (∀ j, j ≠ i → B j = A j) ∧
      B i ⬝ᵥ B i ≤ A i ⬝ᵥ A i ∧ (∀ j ∈ s, B i ⬝ᵥ B j = 0) := by
  induction s using Finset.induction with
  | empty => exact ⟨A, rfl, fun _ _ => rfl, le_rfl, by simp⟩
  | insert j s hj ih =>
    have hne : i ≠ j := fun h => hi (mem_insert.mpr (.inl h))
    have his : i ∉ s := fun h => hi (mem_insert_of_mem h)
    obtain ⟨B, hd, he, hl, hh⟩ := ih his fun a ha b hb =>
      h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)
    obtain ⟨c, hc, hle⟩ := row_subtract (B i) (B j)
    refine ⟨B.updateRow i (B i + c • B j), (det_updateRow_add_smul_self B hne c).trans hd,
      fun k hk => (updateRow_ne hk).trans (he k hk), ?_, ?_⟩
    · rw [updateRow_self]
      exact hle.trans hl
    intro k hk
    have hki : k ≠ i := ne_of_mem_of_not_mem hk hi
    rw [updateRow_self, updateRow_ne hki]
    rcases mem_insert.mp hk with rfl | hk'
    · exact hc
    have hjk : j ≠ k := ne_of_mem_of_not_mem hk' hj |>.symm
    rw [add_dotProduct, hh k hk', smul_dotProduct, he j hne.symm, he k hki,
      h _ (mem_insert_self _ _) _ hk hjk, smul_zero, zero_add]

theorem row_orthogonalize (A : Matrix ι ι ℝ) (s : Finset ι) :
    ∃ B : Matrix ι ι ℝ, B.det = A.det ∧ RowsOrthogonal B s ∧
      ∀ i, B i ⬝ᵥ B i ≤ A i ⬝ᵥ A i := by
  induction s using Finset.induction with
  | empty => exact ⟨A, rfl, by simp [RowsOrthogonal], fun _ => le_rfl⟩
  | insert i s hi ih =>
    obtain ⟨B, hd, ho, hl⟩ := ih
    obtain ⟨C, hd', he, hh, hx⟩ := row_project B i s hi ho
    refine ⟨C, hd'.trans hd, ?_, ?_⟩
    · intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | ha'
      · exact hx _ ((mem_insert.mp hb).resolve_left hab.symm)
      rcases mem_insert.mp hb with rfl | hb'
      · rw [dotProduct_comm]
        exact hx _ ha'
      rw [he a (ne_of_mem_of_not_mem ha' hi), he b (ne_of_mem_of_not_mem hb' hi)]
      exact ho _ ha' _ hb' hab
    · intro a
      by_cases h : a = i
      · subst a
        exact hh.trans (hl _)
      rw [he _ h]
      exact hl _

theorem row_determinant (A : Matrix ι ι ℝ) :
    A.det ^ 2 ≤ ∏ i, ∑ j, (A i j) ^ 2 := by
  obtain ⟨B, hd, ho, hl⟩ := row_orthogonalize A univ
  have he : B * Bᵀ = diagonal (fun i => B i ⬝ᵥ B i) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    simp only [transpose_apply]
    change B i ⬝ᵥ B j = _
    split
    · rename_i h
      rw [h]
    · rename_i h
      exact ho _ (mem_univ _) _ (mem_univ _) h
  rw [← hd, sq]
  have hdet := congrArg Matrix.det he
  rw [det_mul, det_transpose, det_diagonal] at hdet
  rw [hdet]
  apply prod_le_prod₀ (fun _ _ => row_nonneg _)
  intro i _
  simpa only [dotProduct, sq] using hl i

end Frankl
