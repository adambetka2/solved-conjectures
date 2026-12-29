module

public import Frankl.EraseCost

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

theorem combined (ha : A ∈ lifts F W L) (T : Finset α) :
    part (lifts F W L) T A = part F (W ∪ T) A := by
  ext B
  rw [mem_part, mem_lifts, mem_part]
  constructor
  · rintro ⟨⟨hb, he⟩, hf⟩
    exact ⟨hb, by rw [inter_union_distrib_left, inter_union_distrib_left, he,
      (mem_lifts.mp ha).2, hf]⟩
  · intro hb
    have hu := mem_part.mpr hb
    have hl := (mem_part.mp (anti subset_union_left hu)).2
    have ht := (mem_part.mp (anti subset_union_right hu)).2
    exact ⟨⟨hb.1, hl.trans (mem_lifts.mp ha).2⟩, ht⟩

noncomputable def fee (F : Finset (Finset α)) (W T A B : Finset α) : ℝ :=
  weight (part F W B) T * drop F W (W ∪ T) A

theorem block_fee (F : Finset (Finset α)) (W T L M : Finset α) :
    (∑ A ∈ lifts F W L, ∑ B ∈ lifts F W M, fee F W T A B) =
      weight (lifts F W M) T * share (lifts F W L) (lifts F W M) T := by
  simp only [share, mul_sum]
  refine sum_congr rfl fun A ha => sum_congr rfl fun B hb => ?_
  rw [fee, drop, drop, part_empty, combined ha, part_eq ha, part_eq hb]

theorem block_bill (F : Finset (Finset α)) (W T L M : Finset α) :
    (∑ A ∈ lifts F W L, ∑ B ∈ lifts F W M, loss F W (W ∪ T) A B) =
      bill (lifts F W L) (lifts F W M) T := by
  refine sum_congr rfl fun A ha => sum_congr rfl fun B hb => ?_
  rw [loss, part_eq ha, part_eq hb, combined ha, combined hb]

theorem fee_total (F : Finset (Finset α)) (W T : Finset α) :
    (∑ A ∈ F, ∑ B ∈ F, fee F W T A B) =
      (∑ B ∈ F, weight (part F W B) T) * (size F W - size F (W ∪ T)) := by
  rw [sum_comm, ← drop_sum, sum_mul]
  simp only [fee, mul_sum]

theorem erase_bound (F : Finset (Finset α)) (W T : Finset α) :
    (∑ B ∈ F, weight (part F W B) T) * (size F W - size F (W ∪ T)) ≤
      pairs F W - pairs F (W ∪ T) := by
  have he :
      ∑ A ∈ F, ∑ B ∈ F, (fee F W T A B + fee F W T B A) ≤
      ∑ A ∈ F, ∑ B ∈ F, 2 * loss F W (W ∪ T) A B := by
    rw [← fibre_pairs F W, ← fibre_pairs F W (fun A B => 2 * loss F W (W ∪ T) A B)]
    refine sum_le_sum fun L _ => sum_le_sum fun M _ => ?_
    simp only [sum_add_distrib, ← mul_sum]
    rw [block_fee, sum_comm (f := fun A B => fee F W T B A), block_fee, block_bill]
    exact charges _ _ _
  simp only [sum_add_distrib, ← mul_sum, loss_sum] at he
  rw [sum_comm (f := fun A B => fee F W T B A), ← two_mul, fee_total] at he
  exact le_of_mul_le_mul_left he (by norm_num)

theorem Deepest.light (hw : Deepest F W) (hc : SupClosed (↑F : Set (Finset α)))
    (hs : T ⊆ ground F \ W) (hn : T.Nonempty) :
    ∑ B ∈ F, weight (part F W B) T < F.card := by
  obtain ⟨x, hx⟩ := hn
  have he := hw.compare hc (S := W ∪ T)
    ⟨subset_union_left, fun h => (mem_sdiff.mp (hs hx)).2 (h (mem_union_right W hx))⟩
    (union_subset hw.subset (hs.trans sdiff_subset))
  exact lt_of_mul_lt_mul_right ((erase_bound F W T).trans_lt he.2.2) he.1.le

open scoped Classical in
theorem Deepest.imbalance (hw : Deepest F W) (hc : SupClosed (↑F : Set (Finset α)))
    (hs : T ⊆ ground F \ W) (hn : T.Nonempty) :
    (F.filter fun A => Blank (part F W A) T).card <
      (F.filter fun A => ¬ Clears (part F W A) T).card := by
  classical
  have he := hw.light hc hs hn
  simp only [weight, sum_add_distrib, sum_boole] at he
  have hh : (F.filter fun A => Blank (part F W A) T).card +
      (F.filter fun A => Clears (part F W A) T).card < F.card := by exact_mod_cast he
  have := card_filter_add_card_filter_not (s := F) (fun A => Clears (part F W A) T)
  omega

end Refinement

end Frankl
