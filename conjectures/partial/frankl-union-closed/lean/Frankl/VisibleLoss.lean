module

public import Frankl.PointEnergy
public import Frankl.DecodedLoss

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

noncomputable def visible (F : Finset (Finset α)) (W S A B : Finset α) :=
  drop (part F W A) ∅ (S \ ground (part F W B)) A

noncomputable def internal (F : Finset (Finset α)) (W S A B : Finset α) : ℝ :=
  if A ∩ W = B ∩ W then drop F W S (A ∪ B) else 0

theorem part_eq (ha : A ∈ lifts F W L) : part F W A = lifts F W L := by
  rw [part, (mem_lifts.mp ha).2]

theorem part_refine (hs : W ⊆ S) (ha : A ∈ lifts F W L) :
    part (lifts F W L) S A = part F S A := by
  ext B
  rw [mem_part]
  constructor
  · rintro ⟨hb, he⟩
    exact mem_part.mpr ⟨(mem_lifts.mp hb).1, he⟩
  · intro hb
    exact ⟨part_eq ha ▸ anti hs hb, (mem_part.mp hb).2⟩

theorem visible_self (ha : A ∈ F) (W S : Finset α) : visible F W S A A = 0 := by
  have he : part (part F W A) (S \ ground (part F W A)) A = part F W A := by
    ext B
    rw [mem_part, and_iff_left_iff_imp]
    intro hb
    rw [disjoint_iff_inter_eq_empty.mp (disjoint_sdiff.mono_left (mem_subset_ground hb)),
      disjoint_iff_inter_eq_empty.mp (disjoint_sdiff.mono_left
        (mem_subset_ground (self ha W)))]
  rw [visible, drop, part_empty, he, sub_self]

theorem internal_le (hc : SupClosed (↑F : Set (Finset α))) (hs : W ⊆ S)
    (ha : A ∈ F) (hb : B ∈ F) : internal F W S A B ≤ loss F W S A B := by
  unfold internal
  split
  next he =>
    have hu : part F W (A ∪ B) = part F W A := by
      simp only [part, union_inter_distrib_right, ← he, union_self]
    have hsub : part F S A ⊻ part F S B ⊆ part F S (A ∪ B) := by
      intro X hx
      obtain ⟨L, hl, M, hm, rfl⟩ := mem_sups.mp hx
      obtain ⟨hl, he⟩ := mem_part.mp hl
      obtain ⟨hm, hf⟩ := mem_part.mp hm
      exact mem_part.mpr ⟨hc hl hm, by
        change (L ∪ M) ∩ S = (A ∪ B) ∩ S
        rw [union_inter_distrib_right, union_inter_distrib_right, he, hf]⟩
    have he' : part F W B = part F W A := by rw [part, part, he]
    rw [drop, loss, hu, he', Mixture.sups_id (closed hc W A)]
    exact sub_le_sub le_rfl (log_le_log (Nat.cast_pos.mpr <| card_pos.mpr <|
      sups_nonempty.mpr ⟨nonempty ha S, nonempty hb S⟩) (Nat.cast_le.mpr <| card_le_card hsub))
  next => exact loss_nonneg hs ha hb

theorem distinct_loss (hs : W ⊆ S) (hne : L ≠ M) (F : Finset (Finset α)) :
    ∑ A ∈ lifts F W L, ∑ B ∈ lifts F W M,
      (visible F W S A B + visible F W S B A + internal F W S A B) ≤
      ∑ A ∈ lifts F W L, ∑ B ∈ lifts F W M, loss F W S A B := by
  refine le_trans ?_ ((decoded_masks (lifts F W L) (lifts F W M) S).trans ?_)
  · refine sum_le_sum fun A ha => sum_le_sum fun B hb => ?_
    rw [visible, visible, part_eq ha, part_eq hb, internal, (mem_lifts.mp ha).2,
      (mem_lifts.mp hb).2, ite_eq_right hne, add_zero]
  · refine sum_le_sum fun A ha => sum_le_sum fun B hb => ?_
    rw [loss, part_eq ha, part_eq hb, part_refine hs ha, part_refine hs hb]

theorem same_loss (hc : SupClosed (↑F : Set (Finset α))) (hs : W ⊆ S)
    (ha : A ∈ lifts F W L) (hb : B ∈ lifts F W L) :
    visible F W S A B + visible F W S B A + internal F W S A B ≤ loss F W S A B := by
  have he : part F W A = part F W B := (part_eq ha).trans (part_eq hb).symm
  have hl : visible F W S A B = 0 := by
    unfold visible
    rw [← he]
    exact visible_self (mem_lifts.mp ha).1 _ _
  have hr : visible F W S B A = 0 := by
    unfold visible
    rw [he]
    exact visible_self (mem_lifts.mp hb).1 _ _
  rw [hl, hr, add_zero, zero_add]
  exact internal_le hc hs (mem_lifts.mp ha).1 (mem_lifts.mp hb).1

theorem fibre_sum (F : Finset (Finset α)) (W : Finset α) (f : Finset α → ℝ) :
    (∑ L ∈ traces F W, ∑ A ∈ lifts F W L, f A) = ∑ A ∈ F, f A :=
  sum_fiberwise_of_maps_to (g := fun A => A ∩ W)
    (fun _ ha => mem_image_of_mem _ ha) f

theorem fibre_pairs (F : Finset (Finset α)) (W : Finset α)
    (f : Finset α → Finset α → ℝ) :
    (∑ L ∈ traces F W, ∑ M ∈ traces F W, ∑ A ∈ lifts F W L, ∑ B ∈ lifts F W M, f A B) =
      ∑ A ∈ F, ∑ B ∈ F, f A B := by
  rw [← fibre_sum F W (fun A => ∑ B ∈ F, f A B)]
  refine sum_congr rfl fun L _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun A _ => fibre_sum F W (f A)

theorem visible_bound (hc : SupClosed (↑F : Set (Finset α))) (hs : W ⊆ S) :
    2 * (∑ A ∈ F, ∑ B ∈ F, visible F W S A B) +
      (∑ A ∈ F, ∑ B ∈ F, internal F W S A B) ≤ pairs F W - pairs F S := by
  have he :
      ∑ A ∈ F, ∑ B ∈ F, (visible F W S A B + visible F W S B A + internal F W S A B) ≤
      ∑ A ∈ F, ∑ B ∈ F, loss F W S A B := by
    rw [← fibre_pairs F W, ← fibre_pairs F W (loss F W S)]
    refine sum_le_sum fun L _ => sum_le_sum fun M _ => ?_
    by_cases h : L = M
    · subst M
      exact sum_le_sum fun _ ha => sum_le_sum fun _ hb => same_loss hc hs ha hb
    exact distinct_loss hs h F
  simp only [sum_add_distrib, loss_sum] at he
  rw [two_mul]
  rwa [sum_comm (f := fun A B => visible F W S B A)] at he

theorem internal_diagonal (hc : SupClosed (↑F : Set (Finset α))) (hs : W ⊆ S) :
    size F W - size F S ≤ ∑ A ∈ F, ∑ B ∈ F, internal F W S A B := by
  rw [← drop_sum]
  refine sum_le_sum fun A ha => ?_
  have he : internal F W S A A = drop F W S A := by simp [internal]
  rw [← he]
  refine single_le_sum (f := internal F W S A) (fun B hb => ?_) ha
  unfold internal
  split
  · exact drop_nonneg hs (hc ha hb)
  exact le_rfl

theorem Deepest.mask (hw : Deepest F W) (hc : SupClosed (↑F : Set (Finset α)))
    (hs : W ⊂ S) (hg : S ⊆ ground F) :
    2 * (∑ A ∈ F, ∑ B ∈ F, visible F W S A B) +
      (∑ A ∈ F, ∑ B ∈ F, internal F W S A B) < F.card * (size F W - size F S) :=
  (visible_bound hc hs.1).trans_lt (hw.compare hc hs hg).2.2

end Refinement

end Frankl
