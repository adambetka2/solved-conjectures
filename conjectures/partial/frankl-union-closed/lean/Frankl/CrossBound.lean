module

public import Frankl.CrossCriterion

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

variable {S T : Finset α} {D E H : Finset (Finset α)} {m n k i j : ℕ}

open Real

theorem CrossPair.frequency_le (h : CrossPair F G) (x : α) :
    frequency F x + frequency G x ≤ 1 := by
  have hp : (0 : ℝ) < F.card := Nat.cast_pos.mpr (card_pos.mpr h.left)
  have hq : (0 : ℝ) < G.card := Nat.cast_pos.mpr (card_pos.mpr h.right)
  have hc : (G.card : ℝ) * degree F x + F.card * degree G x ≤ F.card * (G.card : ℝ) := by
    exact_mod_cast h.cap x
  rw [frequency, frequency]
  field_simp
  linarith

theorem sum_two (f : ULift.{u} Bool → ℝ) : ∑ i, f i = f ⟨true⟩ + f ⟨false⟩ := by
  rw [← Fintype.sum_bool (fun i => f ⟨i⟩)]
  exact Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl

theorem PairCriterion.log_bound (h : PairCriterion.{u}) (hc : CrossPair F G) :
    log F.card + log G.card ≤ 2 * log (F ⊻ G).card := by
  let C := fun i : ULift.{u} Bool => if i.down then F else G
  have hn : ∀ i, (C i).Nonempty := by
    rintro ⟨_ | _⟩
    · exact hc.right
    · exact hc.left
  have hu : ∀ i, SupClosed (↑(C i) : Set (Finset α)) := by
    rintro ⟨_ | _⟩
    · exact hc.second
    · exact hc.first
  have hs : ∀ x, 2 * ∑ i, frequency (C i) x ≤ Fintype.card (ULift.{u} Bool) := by
    intro x
    rw [sum_two, Fintype.card_ulift, Fintype.card_bool]
    change 2 * (frequency F x + frequency G x) ≤ ((2 : ℕ) : ℝ)
    push_cast
    linarith [hc.frequency_le x]
  have hb := h _ _ C hn hu hs
  simp only [pairTotal, logTotal, sum_two, Fintype.card_ulift, Fintype.card_bool, Nat.cast_ofNat,
    C, Bool.false_eq_true, ite_false, ite_true, Mixture.sups_id hc.first, Mixture.sups_id hc.second,
    sups_comm G F] at hb
  linarith

theorem PairCriterion.cross (h : PairCriterion.{u}) : CrossCriterion.{u} := by
  intro β _ D E hc
  have hd : (0 : ℝ) < D.card := Nat.cast_pos.mpr (card_pos.mpr hc.left)
  have he : (0 : ℝ) < E.card := Nat.cast_pos.mpr (card_pos.mpr hc.right)
  have hu : (0 : ℝ) < (D ⊻ E).card := Nat.cast_pos.mpr (card_pos.mpr (hc.left.sups hc.right))
  have hl : (D.card : ℝ) * E.card ≤ ((D ⊻ E).card : ℝ)^2 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul hd.ne' he.ne', log_pow, Nat.cast_ofNat]
    exact h.log_bound hc
  exact_mod_cast hl

theorem CrossCriterion.absorption (h : CrossCriterion.{u}) : AbsorptionCriterion.{u} := by
  intro β _ D E hc hs
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hc.right)
  rw [← sq]
  exact (h _ D E hc).trans (Nat.pow_le_pow_left (card_le_card hs) _)

end Frankl
