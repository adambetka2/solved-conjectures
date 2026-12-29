module

public import Frankl.TracePrices

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

variable {S T P Q : Finset α} {D E H : Finset (Finset α)}

namespace Mixture

variable {w : Finset (Finset α) → ℝ}

theorem Represents.absence_sum (hw : Represents F w) (x : α) :
    ∑ D ∈ blocks F, (w D * D.card) * absence D x =
      ((F.card : ℝ) - Frankl.degree F x) * log 2 := by
  calc
    _ = ∑ D ∈ blocks F, (w D * D.card - w D * Frankl.degree D x) * log 2 := by
      refine sum_congr rfl fun D hd => ?_
      rw [mul_assoc, absence_total (mem_blocks.mp hd).2.1, ← mul_assoc, mul_sub]
    _ = _ := by rw [← sum_mul, sum_sub_distrib, hw.total, hw.degree]

theorem form_identity (F : Finset (Finset α)) (w : Finset (Finset α) → ℝ) :
    form F w w = 2 * ((∑ D ∈ blocks F, ∑ E ∈ blocks F,
      (w D * D.card) * (w E * E.card) * log (D ⊻ E).card) -
      (∑ D ∈ blocks F, w D * D.card) * (∑ D ∈ blocks F, w D * D.card * log D.card)) := by
  let a := fun D E : Finset (Finset α) => (w D * D.card) * (w E * E.card * log E.card)
  have he :
      form F w w = ∑ D ∈ blocks F, ∑ E ∈ blocks F,
        (2 * ((w D * D.card) * (w E * E.card) * log (D ⊻ E).card) - a D E - a E D) := by
    unfold form potential
    refine sum_congr rfl fun D _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun E _ => ?_
    unfold kernel a
    ring
  have ha :
      (∑ D ∈ blocks F, ∑ E ∈ blocks F, a D E) =
      (∑ D ∈ blocks F, w D * D.card) * (∑ D ∈ blocks F, w D * D.card * log D.card) := by
    rw [sum_mul]
    simp only [a, mul_sum]
  simp only [sum_sub_distrib, ← mul_sum] at he
  rw [sum_comm (f := fun D E => a E D), ha] at he
  rw [he]
  ring

theorem Represents.boolean (hw : Represents F w) (hs : ∀ x, 2 * Frankl.degree F x ≤ F.card)
    (hb : ∀ D ∈ blocks F, 0 < w D → ∃ P, BooleanTrace D P) : 0 ≤ form F w w := by
  rw [form_identity]
  refine mul_nonneg (by norm_num) (sub_nonneg.mpr ?_)
  apply weighted_product (C := id) (w := fun D => w D * D.card)
  · exact fun D _ => mul_nonneg (hw.1.1 D) (Nat.cast_nonneg _)
  · intro D hd hp
    exact hb D hd (pos_of_mul_pos_left hp (Nat.cast_nonneg _))
  · intro x
    dsimp only [id]
    rw [hw.total, hw.absence_sum]
    exact half_cost (hs x)

theorem required_block (hw : Represents F w) (hs : ∀ x, 2 * Frankl.degree F x ≤ F.card)
    (hn : form F w w < 0) : ∃ D ∈ blocks F, 0 < w D ∧ ∀ P, ¬ BooleanTrace D P := by
  by_contra! h
  exact hn.not_ge (hw.boolean hs h)

end Mixture

namespace Refinement

theorem average_absence (F : Finset (Finset α)) (W : Finset α) (x : α) :
    ∑ A ∈ F, absence (part F W A) x = ((F.card : ℝ) - degree F x) * log 2 := by
  let g := fun A : Finset α => (1 - (if x ∈ A then 1 else 0) : ℝ) * log 2
  have he (D : Finset (Finset α)) : ∑ A ∈ D, g A =
      ((D.card : ℝ) - degree D x) * log 2 := by
    unfold g
    rw [← sum_mul, sum_sub_distrib, sum_const, sum_boole, nsmul_eq_mul, mul_one, degree]
  rw [← he F, ← fibre_sum F W, ← fibre_sum F W g]
  refine sum_congr rfl fun L hl => ?_
  obtain ⟨A, ha, rfl⟩ := mem_image.mp hl
  rw [sum_congr rfl (g := fun _ => absence (lifts F W (A ∩ W)) x)
    (fun B hb => by rw [part_eq hb]), sum_const, nsmul_eq_mul, he]
  exact absence_total (nonempty ha W) x

theorem required_fibre (hs : ∀ x, 2 * degree F x ≤ F.card) (hn : energy F W < 0) :
    ∃ L ∈ traces F W, ∀ P, ¬ BooleanTrace (lifts F W L) P := by
  by_contra! h
  have hb : ∀ A ∈ F, 0 < (1 : ℝ) → ∃ P, BooleanTrace (part F W A) P :=
    fun A ha _ => h _ (mem_image_of_mem (· ∩ W) ha)
  have hu : ∀ x, (∑ _A ∈ F, (1 : ℝ)) * log 2 ≤
      2 * ∑ A ∈ F, 1 * absence (part F W A) x := by
    intro x
    simp only [one_mul, sum_const, nsmul_eq_mul, mul_one, average_absence]
    exact half_cost (hs x)
  apply hn.not_ge
  unfold energy
  apply sub_nonneg.mpr
  simpa only [one_mul, sum_const, nsmul_eq_mul, mul_one, pairs, size] using
    weighted_product (C := part F W) (w := fun _ => 1) (fun _ _ => zero_le_one) hb hu

end Refinement

end Frankl
