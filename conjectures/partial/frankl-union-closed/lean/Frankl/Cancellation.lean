module

public import Frankl.MoebiusGap

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open IncidenceAlgebra

theorem meet_total (hc : InfClosed (↑F : Set (Finset α))) (w : F → ℝ) (Y : F) :
    (∑ Z : F, meetMass w Y Z) = ∑ X : F, w X := by
  unfold meetMass
  rw [sum_comm]
  apply sum_congr rfl
  intro X _
  have he (Z : F) : X.1 ∩ Y.1 = Z.1 ↔ meeting hc Y X = Z :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  simp_rw [he]
  simp

theorem moebius_norm (hc : InfClosed (↑F : Set (Finset α))) {w : F → ℝ}
    (hw : ∀ X, 0 < w X) (Y : F) :
    (∑ Z : F, |mu ℝ Z Y|) ^ 2 ≤ (∑ X : F, w X) * meetCost w Y := by
  rw [← meet_total hc w Y]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun Z _ => meetMass_nonneg hw _ Z)
    (fun Z _ => div_nonneg (sq_nonneg _) (meetMass_nonneg hw _ Z))
  intro Z _
  rw [sq_abs]
  by_cases hz : Z ≤ Y
  · rw [mul_div_cancel₀ _ (meetMass_pos hw Y Z hz).ne']
  · rw [apply_eq_zero_of_not_le hz]
    simp

theorem moebius_product (hc : InfClosed (↑F : Set (Finset α))) :
    (∏ Y : F, (∑ Z : F, |mu ℝ Z Y|) ^ 2) ≤
      ∏ Y : F, (F.card : ℝ) * meetCost (fun _ : F => 1) Y := by
  apply prod_le_prod₀ (fun _ _ => sq_nonneg _)
  intro Y _
  simpa using moebius_norm hc (fun _ : F => one_pos) Y

theorem MoebiusGap.defect (hc : InfClosed (↑F : Set (Finset α))) (h : MoebiusGap F) :
    ∃ Y : F, (F.card : ℝ) * meetCost (fun _ : F => 1) Y <
      ((F.filter (· ⊆ Y.1)).card : ℝ) ^ 2 ∧
      (∑ Z : F, |mu ℝ Z Y|) < ((F.filter (· ⊆ Y.1)).card : ℝ) := by
  have hex : ∃ Y : F, (F.card : ℝ) * meetCost (fun _ : F => 1) Y <
      ((F.filter (· ⊆ Y.1)).card : ℝ) ^ 2 := by
    by_contra! hh
    exact h.not_ge (prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun Y _ => hh Y))
  obtain ⟨Y, hy⟩ := hex
  refine ⟨Y, hy, ?_⟩
  have hs : (∑ Z : F, |mu ℝ Z Y|) ^ 2 ≤ (F.card : ℝ) * meetCost (fun _ : F => 1) Y := by
    simpa using moebius_norm hc (fun _ : F => one_pos) Y
  exact lt_of_not_ge fun he => (hs.trans_lt hy).not_ge (pow_le_pow_left₀ (by positivity) he 2)

theorem moebius_cast (Z Y : F) : (mu ℤ Z Y : ℝ) = mu ℝ Z Y := by
  induction Y using WellFoundedLT.induction with
  | ind Y ih =>
    by_cases h : Z = Y
    · simp [h]
    rw [mu_eq_neg_sum_Ico_of_ne h, mu_eq_neg_sum_Ico_of_ne h, Int.cast_neg, Int.cast_sum]
    congr 1
    exact sum_congr rfl fun T ht => ih T (mem_Ico.mp ht).2

theorem MoebiusGap.cancellation (hc : InfClosed (↑F : Set (Finset α))) (h : MoebiusGap F) :
    ∃ Y Z : F, Z < Y ∧ mu ℤ Z Y = 0 := by
  obtain ⟨Y, -, hy⟩ := h.defect hc
  by_contra! he
  apply hy.not_ge
  rw [← sum_boole (R := ℝ), ← sum_coe_sort F (fun A => if A ⊆ Y.1 then (1 : ℝ) else 0)]
  apply sum_le_sum
  intro Z _
  split
  · rename_i hZ
    have hz : Z ≤ Y := hZ
    have hn : mu ℤ Z Y ≠ 0 := by
      rcases hz.eq_or_lt with rfl | ht
      · simp
      · exact he Y Z ht
    rw [← moebius_cast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hn
  · exact abs_nonneg _

end Frankl
