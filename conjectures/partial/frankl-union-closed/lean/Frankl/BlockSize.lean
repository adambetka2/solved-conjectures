module

public import Frankl.MissingParts

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

variable {T D E : Finset (Finset α)} {C : Finset α}

open Real

theorem Blocks.mass (h : Blocks T) (hp : ∀ i ∈ ground T, 2 * degree F i ≤ F.card) :
    T.card * F.card ≤ 2 * ∑ A ∈ F, (partialBlocks T A).card := by
  have he : (∑ A ∈ F, (partialBlocks T A).card) =
      ∑ C ∈ T, (F.filter fun A => ¬ C ⊆ A).card := by
    unfold partialBlocks
    simp_rw [card_filter]
    exact sum_comm
  rw [he, mul_sum, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro C hc
  obtain ⟨i, hi⟩ := h.inhabited _ hc
  have hs : (F.filter fun A => C ⊆ A).card ≤ degree F i := by
    apply card_le_card
    intro A ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2 hi⟩
  have := card_filter_add_card_filter_not (s := F) (fun A => C ⊆ A)
  have := hp i (mem_ground.mpr ⟨C, hc, hi⟩)
  omega

theorem Blocks.lower (h : Blocks T) (hu : ∀ A ∈ F, ∀ C ∈ T, A ∪ C ∈ F) :
    IsLowerSet (↑(F.image (missingParts T)) : Set (Finset (Finset α))) := by
  apply Strips.lower (W := ground (F.image (missingParts T))) _ Subset.rfl
  intro M _ R hr
  obtain ⟨A, ha, rfl⟩ := mem_image.mp hr
  by_cases hm : M ∈ missingParts T A
  · obtain ⟨C, hc, rfl⟩ := mem_image.mp hm
    rw [h.erase hc]
    exact mem_image_of_mem _ (hu _ ha _ (mem_filter.mp hc).1)
  · rw [erase_eq_of_notMem hm]
    exact mem_image_of_mem _ ha

theorem Blocks.size (h : Blocks T) (hu : ∀ A ∈ F, ∀ C ∈ T, A ∪ C ∈ F)
    (hn : F.Nonempty) (hf : ∀ A ∈ F, A \ ground T = R)
    (hm : T.card * F.card ≤ 2 * ∑ A ∈ F, (partialBlocks T A).card) :
    2 ^ T.card ≤ F.card := by
  have hi : Set.InjOn (missingParts T) (↑F : Set (Finset α)) :=
    fun A ha B hb hh => missing_inj ((hf A ha).trans (hf B hb).symm) hh
  have hsum := lower_average (h.lower hu)
  rw [sum_image hi, card_image_of_injOn hi] at hsum
  simp_rw [h.parts_card] at hsum
  have hr : (T.card : ℝ) * F.card ≤
      2 * ∑ A ∈ F, ((partialBlocks T A).card : ℝ) := by exact_mod_cast hm
  have hpos : (0 : ℝ) < F.card := by exact_mod_cast card_pos.mpr hn
  have hp := mul_le_mul_of_nonneg_right hr (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have hl : log ((2 : ℝ) ^ T.card) ≤ log F.card := by
    rw [log_pow]
    apply le_of_mul_le_mul_left _ hpos
    linarith
  exact_mod_cast (log_le_log_iff (by positivity) hpos).mp hl

theorem Blocks.exterior (h : Blocks T) (hu : ∀ A ∈ F, ∀ C ∈ T, A ∪ C ∈ F)
    (hn : F.Nonempty) (hp : ∀ i ∈ ground T, 2 * degree F i ≤ F.card) :
    ∃ R, 2 ^ T.card ≤ (F.filter fun A => A \ ground T = R).card := by
  let f := fun A => A \ ground T
  let K := F.image f
  let G := fun R => F.filter fun A => f A = R
  have hf : ∀ A ∈ F, f A ∈ K := fun _ h => mem_image_of_mem f h
  have hcard : F.card = ∑ R ∈ K, (G R).card := card_eq_sum_card_fiberwise
    (show Set.MapsTo f (↑F : Set (Finset α)) ↑K from hf)
  by_contra! hbad
  have ht : ∀ R ∈ K,
      2 * (∑ A ∈ G R, (partialBlocks T A).card) < T.card * (G R).card := by
    intro R hr
    by_contra! hh
    have hg : (G R).Nonempty := by
      obtain ⟨A, ha, he⟩ := mem_image.mp hr
      exact ⟨A, mem_filter.mpr ⟨ha, he⟩⟩
    have hc : ∀ A ∈ G R, ∀ C ∈ T, A ∪ C ∈ G R := by
      intro A ha C hc
      obtain ⟨ha, he⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨hu _ ha _ hc, Eq.trans ?_ he⟩
      ext x
      simp only [f, mem_sdiff, mem_union]
      have hcg : x ∈ C → x ∈ ground T := fun hx => mem_subset_ground hc hx
      tauto
    exact (hbad R).not_ge (h.size hc hg (R := R) (fun _ ha => (mem_filter.mp ha).2) hh)
  have he := sum_lt_sum_of_nonempty (show K.Nonempty from hn.image _) ht
  rw [← mul_sum, ← mul_sum, ← hcard] at he
  have hs : (∑ R ∈ K, ∑ A ∈ G R, (partialBlocks T A).card) =
      ∑ A ∈ F, (partialBlocks T A).card := sum_fiberwise_of_maps_to hf _
  rw [hs] at he
  exact he.not_ge (h.mass hp)

theorem Blocks.fixed (h : Blocks T) (hu : ∀ A ∈ F, ∀ C ∈ T, A ∪ C ∈ F)
    (hn : F.Nonempty) (hp : ∀ i ∈ ground T, 2 * degree F i ≤ F.card)
    (hs : F.card ≤ 2 ^ T.card) :
    ∃ R, ∀ A ∈ F, A \ ground T = R := by
  obtain ⟨R, hr⟩ := h.exterior hu hn hp
  have he := eq_of_subset_of_card_le (filter_subset (fun A => A \ ground T = R) F) (hs.trans hr)
  exact ⟨R, fun A ha => (mem_filter.mp (he.symm ▸ ha : A ∈ F.filter (fun B => B \ ground T = R))).2⟩

end Frankl
