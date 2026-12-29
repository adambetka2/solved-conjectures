module

public import Frankl.ActiveMass
public import Frankl.Fibres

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

def part (F : Finset (Finset α)) (W A : Finset α) := lifts F W (A ∩ W)

noncomputable def size (F : Finset (Finset α)) (W : Finset α) : ℝ :=
  ∑ A ∈ F, log (part F W A).card

noncomputable def pairs (F : Finset (Finset α)) (W : Finset α) : ℝ :=
  ∑ A ∈ F, ∑ B ∈ F, log (part F W A ⊻ part F W B).card

noncomputable def energy (F : Finset (Finset α)) (W : Finset α) : ℝ :=
  pairs F W - F.card * size F W

noncomputable def drop (F : Finset (Finset α)) (W S A : Finset α) : ℝ :=
  log (part F W A).card - log (part F S A).card

noncomputable def loss (F : Finset (Finset α)) (W S A B : Finset α) : ℝ :=
  log (part F W A ⊻ part F W B).card - log (part F S A ⊻ part F S B).card

structure Deepest (F : Finset (Finset α)) (W : Finset α) : Prop where
  subset : W ⊆ ground F
  minimal : ∀ S ⊆ ground F, energy F W ≤ energy F S
  strict : ∀ S ⊆ ground F, W ⊂ S → energy F W < energy F S

@[simp] theorem mem_part : B ∈ part F W A ↔ B ∈ F ∧ B ∩ W = A ∩ W := mem_lifts

theorem self (ha : A ∈ F) (W : Finset α) : A ∈ part F W A := mem_part.mpr ⟨ha, rfl⟩

theorem nonempty (ha : A ∈ F) (W : Finset α) : (part F W A).Nonempty := ⟨A, self ha W⟩

theorem closed (hc : SupClosed (↑F : Set (Finset α))) (W A : Finset α) :
    SupClosed (↑(part F W A) : Set (Finset α)) := by
  intro L hl M hm
  obtain ⟨hl, he⟩ := mem_part.mp hl
  obtain ⟨hm, hf⟩ := mem_part.mp hm
  exact mem_part.mpr ⟨hc hl hm, by
    change (L ∪ M) ∩ W = A ∩ W
    rw [union_inter_distrib_right, he, hf, union_self]⟩

theorem anti (hs : W ⊆ S) : part F S A ⊆ part F W A := by
  intro B hb
  obtain ⟨hb, he⟩ := mem_part.mp hb
  refine mem_part.mpr ⟨hb, ?_⟩
  simpa only [inter_assoc, inter_eq_right.mpr hs] using congrArg (· ∩ W) he

theorem part_empty (F : Finset (Finset α)) (A : Finset α) : part F ∅ A = F := by
  ext B
  simp

theorem part_full (ha : A ∈ F) : part F (ground F) A = {A} := by
  ext B
  rw [mem_part, mem_singleton]
  constructor
  · rintro ⟨hb, he⟩
    rwa [inter_eq_left.mpr (mem_subset_ground ha),
      inter_eq_left.mpr (mem_subset_ground hb)] at he
  · rintro rfl
    exact ⟨ha, rfl⟩

theorem energy_empty (hc : SupClosed (↑F : Set (Finset α))) : energy F ∅ = 0 := by
  simp [energy, pairs, size, part_empty, Mixture.sups_id hc]

theorem energy_full (F : Finset (Finset α)) : energy F (ground F) = 0 := by
  have he : size F (ground F) = 0 := by
    refine sum_eq_zero fun A ha => ?_
    simp [part_full ha]
  have hp : pairs F (ground F) = 0 := by
    refine sum_eq_zero fun A ha => sum_eq_zero fun B hb => ?_
    simp [part_full ha, part_full hb]
  rw [energy, he, hp, mul_zero, sub_zero]

theorem drop_sum (F : Finset (Finset α)) (W S : Finset α) :
    (∑ A ∈ F, drop F W S A) = size F W - size F S := by
  simp only [drop, size, sum_sub_distrib]

theorem loss_sum (F : Finset (Finset α)) (W S : Finset α) :
    (∑ A ∈ F, ∑ B ∈ F, loss F W S A B) = pairs F W - pairs F S := by
  simp only [loss, pairs, sum_sub_distrib]

theorem drop_nonneg (hs : W ⊆ S) (ha : A ∈ F) : 0 ≤ drop F W S A :=
  sub_nonneg.mpr (log_le_log (Nat.cast_pos.mpr (card_pos.mpr (nonempty ha S)))
    (Nat.cast_le.mpr <| card_le_card <| anti hs))

theorem loss_nonneg (hs : W ⊆ S) (ha : A ∈ F) (hb : B ∈ F) :
    0 ≤ loss F W S A B :=
  sub_nonneg.mpr (log_le_log (Nat.cast_pos.mpr <| card_pos.mpr <|
    sups_nonempty.mpr ⟨nonempty ha S, nonempty hb S⟩)
    (Nat.cast_le.mpr <| card_le_card <| sups_subset (anti hs) (anti hs)))

theorem loss_comm (F : Finset (Finset α)) (W S A B : Finset α) :
    loss F W S A B = loss F W S B A := by
  unfold loss
  rw [sups_comm (part F W A), sups_comm (part F S A)]

theorem loss_self (hc : SupClosed (↑F : Set (Finset α))) (W S A : Finset α) :
    loss F W S A A = drop F W S A := by
  simp only [loss, drop, Mixture.sups_id (closed hc W A), Mixture.sups_id (closed hc S A)]

theorem diagonal (hc : SupClosed (↑F : Set (Finset α))) (hs : W ⊆ S) :
    size F W - size F S ≤ pairs F W - pairs F S := by
  rw [← loss_sum, ← drop_sum]
  refine sum_le_sum fun A ha => ?_
  rw [← loss_self hc]
  exact single_le_sum (f := loss F W S A) (fun _ hb => loss_nonneg hs ha hb) ha

theorem deepest_exists (F : Finset (Finset α)) : ∃ W, Deepest F W := by
  classical
  obtain ⟨T, ht, hm⟩ := exists_min_image (ground F).powerset (energy F)
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  obtain ⟨W, hw, hmax⟩ := exists_max_image
    ((ground F).powerset.filter fun W => energy F W = energy F T)
    Finset.card ⟨T, mem_filter.mpr ⟨ht, rfl⟩⟩
  obtain ⟨hw, he⟩ := mem_filter.mp hw
  refine ⟨W, mem_powerset.mp hw, fun S hs => he.trans_le (hm S (mem_powerset.mpr hs)),
    fun S hs hlt => ?_⟩
  have hx := mem_powerset.mpr hs
  refine lt_of_le_of_ne (he.trans_le (hm S hx)) ?_
  intro h
  exact (card_lt_card hlt).not_ge (hmax S (mem_filter.mpr ⟨hx, h.symm.trans he⟩))

theorem Deepest.compare (hw : Deepest F W) (hc : SupClosed (↑F : Set (Finset α)))
    (hs : W ⊂ S) (hg : S ⊆ ground F) :
    0 < size F W - size F S ∧ size F W - size F S ≤ pairs F W - pairs F S ∧
      pairs F W - pairs F S < F.card * (size F W - size F S) := by
  have he := hw.strict S hg hs
  unfold energy at he
  have hd := diagonal hc hs.1
  have ht : pairs F W - pairs F S < F.card * (size F W - size F S) := by linarith
  refine ⟨?_, hd, ht⟩
  by_contra! h
  have hv : 0 ≤ pairs F W - pairs F S := by
    rw [← loss_sum]
    exact sum_nonneg fun _ ha => sum_nonneg fun _ hb => loss_nonneg hs.1 ha hb
  exact (hv.trans_lt ht).not_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h)

end Refinement

end Frankl
