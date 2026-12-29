module

public import Frankl.MeetMatrix

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Matrix IncidenceAlgebra

variable {w : F → ℝ}

theorem meetMass_nonneg (hw : ∀ X, 0 < w X) (Y Z : F) : 0 ≤ meetMass w Y Z := by
  apply sum_nonneg
  intro X _
  split
  · exact (hw X).le
  · exact le_rfl

theorem meetMass_pos (hw : ∀ X, 0 < w X) (Y Z : F) (hz : Z ≤ Y) : 0 < meetMass w Y Z := by
  apply sum_pos'
  · intro X _
    split
    · exact (hw X).le
    · exact le_rfl
  · refine ⟨Z, mem_univ _, ?_⟩
    rw [inter_eq_left.mpr (show Z.1 ⊆ Y.1 from hz), ite_eq_left rfl]
    exact hw _

theorem meetCost_pos (hw : ∀ X, 0 < w X) (Y : F) : 0 < meetCost w Y := by
  apply sum_pos'
  · exact fun Z _ => div_nonneg (sq_nonneg _) (meetMass_nonneg hw _ _)
  · refine ⟨Y, mem_univ _, ?_⟩
    rw [mu_self, one_pow]
    exact div_pos one_pos (meetMass_pos hw Y Y le_rfl)

noncomputable def meetScore (w : F → ℝ) (Y Z : F) : ℝ :=
  mu ℝ Z Y / meetMass w Y Z

theorem score_sum (w : F → ℝ) (Y : F) :
    lowerSum (meetScore w Y) Y = meetCost w Y := by
  apply sum_congr rfl
  intro Z _
  rw [meetScore, div_mul_eq_mul_div, sq]

theorem score_norm (hc : InfClosed (↑F : Set (Finset α))) (hw : ∀ X, 0 < w X) (Y : F) :
    (∑ X : F, (Real.sqrt (w X) * meetMatrix hc (meetScore w) Y X) ^ 2) = meetCost w Y := by
  rw [← sum_fiberwise univ (meeting hc Y)]
  apply sum_congr rfl
  intro Z _
  have hs : (∑ X : F with meeting hc Y X = Z,
      (Real.sqrt (w X) * meetMatrix hc (meetScore w) Y X) ^ 2) =
      meetMass w Y Z * (meetScore w Y Z) ^ 2 := by
    rw [meetMass, ← sum_filter, sum_mul]
    have he (X : F) : meeting hc Y X = Z ↔ X.1 ∩ Y.1 = Z.1 :=
      ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    simp_rw [← he]
    apply sum_congr rfl
    intro X hx
    rw [meetMatrix, Matrix.of_apply, (mem_filter.mp hx).2, mul_pow, Real.sq_sqrt (hw X).le]
  rw [hs, meetScore, div_pow]
  by_cases h : meetMass w Y Z = 0
  · simp [h]
  field_simp

theorem meet_bound (hc : InfClosed (↑F : Set (Finset α))) : MeetBound F := by
  intro w hw
  let A := meetMatrix hc (meetScore w)
  have he := row_determinant (Matrix.of fun Y X => Real.sqrt (w X) * A Y X)
  rw [Matrix.det_mul_row (fun X => Real.sqrt (w X)) A, mul_pow, ← prod_pow] at he
  have ht (X : F) : Real.sqrt (w X) ^ 2 = w X := Real.sq_sqrt (hw X).le
  simp only [A, meet_determinant, score_sum, Matrix.of_apply, score_norm hc hw, ht] at he
  rw [prod_mul_distrib]
  apply le_of_mul_le_mul_right _ (prod_pos (s := univ) (fun Y _ => meetCost_pos hw Y))
  rw [mul_assoc, ← sq, one_mul]
  exact he

end Frankl
