module

public import Frankl.Reduction

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

def Removable (F : Finset (Finset α)) (A : Finset α) : Prop :=
  A ∈ F ∧ SupClosed (↑(F.erase A) : Set (Finset α))

theorem mem_subset_ground (h : A ∈ F) : A ⊆ ground F :=
  fun _ hx => mem_ground.mpr ⟨A, h, hx⟩

theorem removable_below (h : SupClosed (↑F : Set (Finset α))) (hA : A ∈ F) (hx : x ∈ A) :
    ∃ B, Removable F B ∧ x ∈ B ∧ B ⊆ A := by
  let T := F.filter fun B => x ∈ B ∧ B ⊆ A
  obtain ⟨B, hB, hmin⟩ := T.exists_min_image card ⟨A, mem_filter.mpr ⟨hA, hx, Subset.rfl⟩⟩
  obtain ⟨hBF, hxB, hBA⟩ := mem_filter.mp hB
  refine ⟨B, ⟨hBF, ?_⟩, hxB, hBA⟩
  intro U hU V hV
  obtain ⟨hneU, hUF⟩ := mem_erase.mp hU
  obtain ⟨hneV, hVF⟩ := mem_erase.mp hV
  refine mem_erase.mpr ⟨?_, h hUF hVF⟩
  change U ∪ V ≠ B
  intro he
  subst B
  rcases mem_union.mp hxB with hxu | hxv
  · exact hneU (eq_of_subset_of_card_le subset_union_left
      (hmin U (mem_filter.mpr ⟨hUF, hxu, subset_union_left.trans hBA⟩)))
  · exact hneV (eq_of_subset_of_card_le subset_union_right
      (hmin V (mem_filter.mpr ⟨hVF, hxv, subset_union_right.trans hBA⟩)))

theorem exists_removable (h : SupClosed (↑F : Set (Finset α))) (hx : x ∈ ground F) :
    ∃ A, Removable F A ∧ x ∈ A := by
  obtain ⟨B, hB, hxB⟩ := mem_ground.mp hx
  obtain ⟨A, ha, hxA, _⟩ := removable_below h hB hxB
  exact ⟨_, ha, hxA⟩

theorem degree_erase (h : A ∈ F) (y : α) :
    degree (F.erase A) y = degree F y - if y ∈ A then 1 else 0 := by
  unfold degree
  rw [filter_erase]
  split
  next hy => exact card_erase_of_mem (mem_filter.mpr ⟨h, hy⟩)
  next hy => simp [erase_eq_of_notMem (show A ∉ F.filter (fun B => y ∈ B) by simp [hy])]

def excess (F : Finset (Finset α)) (r : ℕ) : ℕ :=
  ∑ y ∈ ground F, (degree F y - r)

def over (F : Finset (Finset α)) (r : ℕ) : Finset α :=
  (ground F).filter fun y => r < degree F y

@[simp] theorem mem_over {r : ℕ} : x ∈ over F r ↔ r < degree F x := by
  simp only [over, mem_filter]
  exact ⟨And.right, fun hh => ⟨degree_pos.mp (by omega), hh⟩⟩

theorem excess_over (F : Finset (Finset α)) (r : ℕ) :
    excess F r = ∑ y ∈ over F r, (degree F y - r) := by
  symm
  apply sum_subset (filter_subset _ _)
  intro x hx hnx
  exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h => hnx (mem_filter.mpr ⟨hx, h⟩))

theorem excess_erase (h : A ∈ F) (r : ℕ) :
    excess (F.erase A) r + (A ∩ over F r).card = excess F r := by
  let C := A ∩ over F r
  have hc : C ⊆ ground F := inter_subset_left.trans (mem_subset_ground h)
  have he : excess (F.erase A) r = ∑ y ∈ ground F, (degree (F.erase A) y - r) := by
    refine sum_subset (ground_mono (erase_subset _ _)) ?_
    intro y _ hny
    rw [← degree_pos] at hny
    omega
  have hi : C.card = ∑ y ∈ ground F, if y ∈ C then 1 else 0 := by
    rw [← sum_filter, show (ground F).filter (· ∈ C) = C by
      ext y
      simp only [mem_filter]
      exact ⟨And.right, fun hy => ⟨hc hy, hy⟩⟩]
    simp
  change excess (F.erase A) r + C.card = _
  rw [he, hi, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [degree_erase h]
  simp only [C, mem_inter, mem_over]
  by_cases hy : y ∈ A <;> by_cases he' : r < degree F y <;> simp [hy, he'] <;> omega

theorem trim (h : SupClosed (↑F : Set (Finset α))) (r : ℕ) :
    ∃ G ⊆ F, SupClosed (↑G : Set (Finset α)) ∧ (∀ y, degree G y ≤ r) ∧
      F.card ≤ G.card + excess F r := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hz : ∀ y, degree F y ≤ r
    · exact ⟨F, Subset.rfl, h, hz, Nat.le_add_right _ _⟩
    obtain ⟨y, hy⟩ := not_forall.mp hz
    obtain ⟨A, hA, hyA⟩ := exists_removable h (degree_pos.mp (show 0 < degree F y by omega))
    obtain ⟨G, hG, hc, hb, hs⟩ := ih (F.erase A) (erase_ssubset hA.1) hA.2
    have hh : 0 < (A ∩ over F r).card :=
      card_pos.mpr ⟨y, mem_inter.mpr ⟨hyA, mem_over.mpr (by omega)⟩⟩
    have he := excess_erase hA.1 r
    have hf := card_erase_of_mem hA.1
    exact ⟨G, hG.trans (erase_subset _ _), hc, hb, by omega⟩

theorem Smallest.capacity (h : Smallest F) (hG : SupClosed (↑G : Set (Finset α)))
    (hs : G.card ≤ F.card)
    (hlt : G.card < F.card ∨ (ground G).card < (ground F).card)
    {r : ℕ} (hr : 0 < r) : G.card ≤ 2 * r + excess G r := by
  obtain ⟨H, hsub, hc, hb, he⟩ := trim hG r
  by_contra hn
  have hbad : Counterexample H :=
    ⟨hc, ground_nonempty_of_card (by omega), fun x => by have := hb x; omega⟩
  have hmin := h.rows H hbad
  have hle := card_le_card hsub
  have hg := card_le_card (ground_mono hsub)
  have hw := h.width H hbad (by omega)
  omega

theorem Smallest.saving (h : Smallest F) (hA : Removable G A)
    (hs : G.card ≤ F.card) {r : ℕ} (hr : 0 < r) :
    G.card + (A ∩ over G r).card ≤ 2 * r + excess G r + 1 := by
  have hl := card_lt_card (erase_ssubset hA.1)
  have hc := h.capacity hA.2 (by omega) (.inl (by omega)) hr
  have he := excess_erase hA.1 r
  have hg := card_erase_of_mem hA.1
  omega

end Frankl
