module

public import Frankl.EqualDegrees

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G C D U V : Finset (Finset α)} {k n : ℕ}

def BitCriterion : Prop :=
  ∀ (β : Type u) [DecidableEq β] (D E : Finset (Finset β)), EqualPair D E →
    Nonempty (↥D ↪ (↥(D ⊻ E) × Bool))

def Retaining (F C : Finset (Finset α)) (k : ℕ) : Prop :=
  ∃ e : ↥F ↪ (↥C × Fin k), ∀ A : ↥F, A.val ⊆ (e A).1.val

theorem EqualPair.power (h : EqualPair F G) (n : ℕ) :
    EqualPair (copies F (n+1)) (copies G (n+1)) := by
  refine ⟨?_, ?_, copies_closed h.first, copies_closed h.second, ?_, ?_⟩
  · rw [← card_pos, copies_card]
    exact Nat.pow_pos (card_pos.mpr h.left)
  · rw [← card_pos, copies_card]
    exact Nat.pow_pos (card_pos.mpr h.right)
  · rw [copies_card, copies_card, h.size]
  · rintro ⟨i, x⟩ hx
    simp only [copies_ground, mem_union, mem_product, mem_univ, true_and] at hx
    rw [copies_degree, copies_degree, ← h.size, ← Nat.add_mul, h.equal x (mem_union.mpr hx),
      copies_card, Nat.add_sub_cancel, pow_succ']

theorem label_gap (h : C.card < F.card) (k : ℕ) :
    ∃ n : ℕ, (copies C (n+1)).card * k < (copies F (n+1)).card := by
  by_cases hz : C.card = 0
  · refine ⟨0, ?_⟩
    simpa [copies_card, hz] using h
  obtain ⟨n, hn⟩ := Phase.power_gap (m := F.card) (by omega) k
  refine ⟨n, ?_⟩
  rw [copies_card, copies_card, Nat.mul_comm]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left k (Nat.pow_le_pow_left (by omega : C.card ≤ F.card - 1) _))
    (hn.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ n)))

theorem conjecture_iff_bit : Conjecture.{u} ↔ BitCriterion.{u} := by
  rw [conjecture_iff_equal]
  constructor
  · intro h β _ D E hp
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool]
    have := h _ _ _ hp
    omega
  · intro h β _ D E hp
    by_contra! hgap
    obtain ⟨n, hn⟩ := label_gap hgap 2
    obtain ⟨e⟩ := h _ _ _ (hp.power n)
    have ht := Fintype.card_le_of_embedding e
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at ht
    exact hn.not_ge (ht.trans (Nat.mul_le_mul_right _ (card_le_card (Phase.power_sups D E _))))

end Frankl
