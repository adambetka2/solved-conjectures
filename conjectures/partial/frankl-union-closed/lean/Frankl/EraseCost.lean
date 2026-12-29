module

public import Frankl.Restoration

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

namespace Refinement

variable {S T : Finset α} {D E H : Finset (Finset α)}

def Blank (D : Finset (Finset α)) (T : Finset α) : Prop :=
  ∀ A ∈ D, A ∩ T = ∅

open scoped Classical in
noncomputable def weight (D : Finset (Finset α)) (T : Finset α) : ℝ :=
  (if Blank D T then 1 else 0) + (if Clears D T then 1 else 0)

noncomputable def bill (D E : Finset (Finset α)) (T : Finset α) : ℝ :=
  ∑ A ∈ D, ∑ B ∈ E, (log (D ⊻ E).card - log (part D T A ⊻ part E T B).card)

noncomputable def share (D E : Finset (Finset α)) (T : Finset α) : ℝ :=
  ∑ A ∈ D, ∑ _B ∈ E, drop D ∅ T A

theorem Blank.clears (h : Blank D T) : Clears D T := by
  intro L hl
  rw [sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.mpr (h L hl))]
  exact hl

theorem Blank.zero (h : Blank D T) (E : Finset (Finset α)) : share D E T = 0 := by
  refine sum_eq_zero fun A ha => sum_eq_zero fun _ _ => ?_
  have he : part D T A = D := by
    ext L
    rw [mem_part, and_iff_left_iff_imp]
    exact fun hl => (h _ hl).trans (h _ ha).symm
  simp [drop, he, part_empty]

theorem bill_comm (D E : Finset (Finset α)) (T : Finset α) : bill D E T = bill E D T := by
  unfold bill
  rw [sum_comm]
  refine sum_congr rfl fun B _ => sum_congr rfl fun A _ => ?_
  rw [sups_comm D E, sups_comm (part D T A)]

theorem bill_nonneg (D E : Finset (Finset α)) (T : Finset α) : 0 ≤ bill D E T := by
  refine sum_nonneg fun A ha => sum_nonneg fun B hb => ?_
  exact sub_nonneg.mpr (log_le_log (Nat.cast_pos.mpr <| card_pos.mpr <|
    sups_nonempty.mpr ⟨nonempty ha T, nonempty hb T⟩)
    (Nat.cast_le.mpr <| card_le_card <| sups_subset (filter_subset _ _) (filter_subset _ _)))

theorem Clears.bound (h : Clears E T) (D : Finset (Finset α)) : share D E T ≤ bill D E T := by
  have hh : Clears D ∅ := by intro A ha; simpa
  simpa only [drop, sub_self, add_zero, share, bill] using
    route_bound (Subset.rfl : T ⊆ T) (empty_subset T) (disjoint_empty_right _) hh h

theorem charges (D E : Finset (Finset α)) (T : Finset α) :
    weight E T * share D E T + weight D T * share E D T ≤ 2 * bill D E T := by
  classical
  have h := bill_nonneg D E T
  have hd : Clears D T → share E D T ≤ bill D E T :=
    fun hc => (hc.bound E).trans_eq (bill_comm E D T)
  have he : Clears E T → share D E T ≤ bill D E T := fun hc => hc.bound D
  by_cases ha : Blank D T
  · rw [ha.zero, mul_zero, zero_add]
    simpa [weight, ha, ha.clears, one_add_one_eq_two] using
      mul_le_mul_of_nonneg_left (hd ha.clears) (by norm_num : (0 : ℝ) ≤ 2)
  by_cases hb : Blank E T
  · rw [hb.zero, mul_zero, add_zero]
    simpa [weight, hb, hb.clears, one_add_one_eq_two] using
      mul_le_mul_of_nonneg_left (he hb.clears) (by norm_num : (0 : ℝ) ≤ 2)
  rw [two_mul]
  apply add_le_add
  · by_cases hc : Clears E T
    · simpa [weight, hb, hc] using he hc
    · simpa [weight, hb, hc]
  · by_cases hc : Clears D T
    · simpa [weight, ha, hc] using hd hc
    · simpa [weight, ha, hc]

end Refinement

end Frankl
