module

public import Frankl.Deletion
public import Mathlib.Combinatorics.SetFamily.Shatter

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

theorem degree_partition (h : G ⊆ F) (x : α) : degree (F \ G) x + degree G x = degree F x := by
  unfold degree
  rw [show (F \ G).filter (fun B => x ∈ B) =
      F.filter (fun B => x ∈ B) \ G.filter (fun B => x ∈ B) by
    ext B
    simp only [mem_sdiff, mem_filter]
    tauto]
  exact card_sdiff_add_card_eq_card (filter_subset_filter _ h)

theorem excess_partition (h : G ⊆ F) (r : ℕ) :
    excess G r + ∑ x ∈ ground F, min (degree (F \ G) x) (degree F x - r) = excess F r := by
  have he : excess G r = ∑ x ∈ ground F, (degree G x - r) := by
    refine sum_subset (ground_mono h) ?_
    intro x _ hnx
    rw [← degree_pos] at hnx
    omega
  rw [he, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have := degree_partition h x
  omega

theorem Smallest.incidence (h : Smallest F) {H : Finset (Finset α)} (hsub : H ⊆ G)
    (hc : SupClosed (↑H : Set (Finset α))) (hlt : H.card < F.card)
    {r : ℕ} (hr : 0 < r) :
    G.card + ∑ x ∈ ground G, min (degree (G \ H) x) (degree G x - r) ≤
      2 * r + excess G r + (G \ H).card := by
  have := h.capacity hc hlt.le (.inl hlt) hr
  have := excess_partition hsub r
  have := card_sdiff_add_card_eq_card hsub
  omega

theorem Smallest.capacity_of_over (h : Smallest F) (hc : SupClosed (↑G : Set (Finset α)))
    (hs : G.card ≤ F.card) {r : ℕ} (hr : 0 < r) (ho : (over G r).Nonempty) :
    G.card ≤ 2 * r + excess G r := by
  obtain ⟨x, hx⟩ := ho
  obtain ⟨B, hB, hxB⟩ := exists_removable hc (mem_filter.mp hx).1
  have hp := card_pos.mpr (show (B ∩ over G r).Nonempty from ⟨x, mem_inter.mpr ⟨hxB, hx⟩⟩)
  have := h.saving hB hs hr
  omega

theorem Smallest.independent (h : Smallest F) (hc : SupClosed (↑G : Set (Finset α)))
    (hs : G.card ≤ F.card) (he : ∅ ∈ G) {r : ℕ} (hr : 0 < r)
    (heq : G.card = 2 * r + excess G r) (hA : A ∈ G) :
    (G.filter (· ⊆ A)).Shatters (A ∩ over G r) := by
  have hsng : ∀ x ∈ A ∩ over G r, ∃ B ∈ G, B ⊆ A ∧ (A ∩ over G r) ∩ B = {x} := by
    intro x hx
    obtain ⟨B, hb, hxB, hBA⟩ := removable_below hc hA (mem_inter.mp hx).1
    have := h.saving hb hs hr
    have hone : (B ∩ over G r).card ≤ 1 := by omega
    refine ⟨B, hb.1, hBA, ?_⟩
    ext y
    rw [mem_singleton]
    constructor
    · intro hy
      exact card_le_one_iff.mp hone
        (mem_inter.mpr ⟨(mem_inter.mp hy).2, (mem_inter.mp (mem_inter.mp hy).1).2⟩)
        (mem_inter.mpr ⟨hxB, (mem_inter.mp hx).2⟩)
    · rintro rfl
      exact mem_inter.mpr ⟨hx, hxB⟩
  intro T hT
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, mem_filter.mpr ⟨he, empty_subset _⟩, inter_empty _⟩
  | @insert x T _ ih =>
    obtain ⟨B, hB, hBA, hb⟩ := hsng x (hT (mem_insert_self _ _))
    obtain ⟨C, hC, hc'⟩ := ih ((subset_insert _ _).trans hT)
    obtain ⟨hCG, hCA⟩ := mem_filter.mp hC
    exact ⟨B ∪ C, mem_filter.mpr ⟨hc hB hCG, union_subset hBA hCA⟩,
      by rw [inter_union_distrib_left, hb, hc', singleton_union]⟩

theorem excess_zero {r : ℕ} (h : ∀ x, degree F x ≤ r) : excess F r = 0 :=
  sum_eq_zero fun x _ => Nat.sub_eq_zero_of_le (h x)

theorem Counterexample.five (h : Counterexample F) : 5 ≤ F.card := by
  by_contra hn
  have hu : ∀ A ∈ F, A ≠ ∅ → ∀ B ∈ F, B ⊆ A := by
    intro A hA hnA B hB
    obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.mp hnA
    have hsmall := h.small x
    have hone : (F.filter fun C => x ∈ C).card ≤ 1 := by
      unfold degree at hsmall
      omega
    have hAB : A ∪ B = A := card_le_one_iff.mp hone
      (mem_filter.mpr ⟨h.closed hA hB, mem_union_left _ hx⟩) (mem_filter.mpr ⟨hA, hx⟩)
    exact union_eq_left.mp hAB
  have hcard : (F.erase ∅).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro A ha B hb
    obtain ⟨hA, hAF⟩ := mem_erase.mp ha
    obtain ⟨hB, hBF⟩ := mem_erase.mp hb
    exact Subset.antisymm (hu B hBF hB A hAF) (hu A hAF hA B hBF)
  have := h.size
  by_cases he : ∅ ∈ F
  · rw [card_erase_of_mem he] at hcard
    omega
  · rw [erase_eq_of_notMem he] at hcard
    omega

theorem Smallest.odd (h : Smallest F) : ∃ k : ℕ, 2 ≤ k ∧ F.card = 2 * k + 1 := by
  let k := (F.card - 1) / 2
  have h5 := h.five
  have hk : 2 ≤ k := by unfold k; omega
  obtain ⟨x, hx⟩ := h.used
  obtain ⟨B, hB, _⟩ := exists_removable h.closed hx
  have hd : ∀ y, degree F y ≤ k := by
    intro y
    have := h.small y
    unfold k
    omega
  have hs := h.saving hB le_rfl (show 0 < k by omega)
  rw [excess_zero hd] at hs
  exact ⟨k, hk, by unfold k at *; omega⟩

theorem Smallest.spectrum (h : Smallest F) {r : ℕ} (hr : 0 < r) (hh : 2 * r + 1 < F.card) :
    F.card ≤ 2 * r + excess F r := by
  by_cases ho : (over F r).Nonempty
  · exact h.capacity_of_over h.closed le_rfl hr ho
  obtain ⟨x, hx⟩ := h.used
  obtain ⟨B, hB, _⟩ := exists_removable h.closed hx
  have hd : ∀ y, degree F y ≤ r := fun y => le_of_not_gt fun hy => ho ⟨y, mem_over.mpr hy⟩
  have := h.saving hB le_rfl hr
  rw [excess_zero hd] at this
  omega

theorem Smallest.tight (h : Smallest F) {k : ℕ} (hk : F.card = 2 * k + 1) :
    3 ≤ (over F (k - 1)).card ∧ excess F (k - 1) = (over F (k - 1)).card := by
  have h5 := h.five
  have he : excess F (k - 1) = (over F (k - 1)).card := by
    rw [excess_over, sum_const_nat (m := 1), Nat.mul_one]
    intro x hx
    have := mem_over.mp hx
    have := h.small x
    omega
  have := h.spectrum (show 0 < k - 1 by omega) (by omega)
  exact ⟨by omega, he⟩

end Frankl
