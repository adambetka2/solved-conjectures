module

public import Frankl.TripleCover

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

variable {S T P Q : Finset α} {D E H : Finset (Finset α)}

variable {ι : Type u} [Fintype ι] {C : ι → Finset (Finset α)}

namespace Phase

variable {β : Type u} [DecidableEq β] {V : Finset β} {r : ℕ}


theorem slots_card (ι : Type u) [Fintype ι] (r : ℕ) :
    Fintype.card (Slots ι r) = 3 * (Fintype.card ι * r) + 1 := by
  simp [Slots, Core, Fintype.card_option, Fintype.card_prod]
  ring

theorem slots_real (ι : Type u) [Fintype ι] (r : ℕ) :
    (Fintype.card (Slots ι r) : ℝ) = 3 * ((Fintype.card ι : ℝ) * r) + 1 := by
  rw [slots_card]
  push_cast
  rfl

theorem padded_left (C : ι → Finset (Finset α)) (r : ℕ) (V : Finset β) (x : α) :
    ∑ i, frequency (padded C r V i) (.inl x) = 3 * (r : ℝ) * ∑ i, frequency (C i) x := by
  simp only [Fintype.sum_option, padded, empty_frequency, zero_add, Fintype.sum_prod_type, expand,
    frequency_left (state_nonempty _ _), sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum]
  push_cast
  ring

theorem padded_right (h : PairWitness C) (r : ℕ) (V : Finset β) (x : β) :
    ∑ i, frequency (padded C r V i) (.inr x) =
      (Fintype.card ι : ℝ) * r * ∑ j, frequency (state V j) x := by
  simp only [Fintype.sum_option, padded, empty_frequency, zero_add, Fintype.sum_prod_type, expand,
    frequency_right (h.inhabited _), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc]

theorem padded_small (h : PairWitness C) (r : ℕ) (V : Finset β) (x : α ⊕ β) :
    2 * ∑ i, frequency (padded C r V i) x < Fintype.card (Slots ι r) := by
  rw [slots_real]
  cases x with
  | inl x =>
    rw [padded_left]
    linarith [mul_le_mul_of_nonneg_left (h.small x) (Nat.cast_nonneg (α := ℝ) r)]
  | inr x =>
    rw [padded_right h]
    linarith [mul_le_mul_of_nonneg_left (state_frequency V x)
      (show 0 ≤ (Fintype.card ι : ℝ) * r by positivity)]

end Phase

end Frankl
