module

public import Frankl.FirstVariation

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

namespace Mixture

variable {D E H : Finset (Finset α)} {w v u : Finset (Finset α) → ℝ}

structure Pieces (D G H : Finset (Finset α)) : Prop where
  left : G ∈ blocks D
  right : H ∈ blocks D
  disjoint : Disjoint G H
  cover : G ∪ H = D

theorem Pieces.add (h : Pieces D G H) : G.card + H.card = D.card :=
  h.cover ▸ (card_union_of_disjoint h.disjoint).symm

theorem Pieces.test (h : Pieces F G H) : Represents F (atom G + atom H) := by
  apply cover_of_loads
  · intro E
    simp only [Pi.add_apply, atom]
    split <;> split <;> norm_num
  · intro E he
    have hg : E ≠ G := fun h' => he (h'.symm ▸ h.left)
    have hh : E ≠ H := fun h' => he (h'.symm ▸ h.right)
    simp [atom, hg, hh]
  · intro A ha
    rw [load_add, load_atom h.left, load_atom h.right]
    rw [← h.cover] at ha
    rcases mem_union.mp ha with hg | hh
    · simp [hg, disjoint_left.mp h.disjoint hg]
    · simp [hh, disjoint_right.mp h.disjoint hh]

theorem Pieces.cost (h : Pieces F G H) :
    form F (atom G + atom H) (atom G + atom H) = 2 * kernel G H := by
  have hg := h.left
  have hh := h.right
  rw [form_add, form_comm F (atom G), form_comm F (atom H), form_add, form_add,
    form_pair hg hg, form_pair hh hg, form_pair hg hh, form_pair hh hh,
    kernel_zero (mem_blocks.mp hg).2.2, kernel_zero (mem_blocks.mp hh).2.2, kernel_comm H G]
  ring

theorem kernel_neg (hg : G.Nonempty) (hh : H.Nonempty) (hlt : H.card < G.card)
    (hs : G ⊻ H ⊆ H) : kernel G H < 0 := by
  have hc : 0 < (H.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hh)
  have hd : 0 < (G.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hg)
  have ha := log_lt_log hc (Nat.cast_lt.mpr hlt)
  have hp := card_pos.mpr (sups_nonempty.mpr ⟨hg, hh⟩)
  have hu := log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr (card_le_card hs))
  exact mul_neg_of_pos_of_neg (mul_pos hd hc) (by linarith)

structure Slice (D G H : Finset (Finset α)) (x : α) : Prop extends Pieces D G H where
  lower : x ∉ ground G
  upper : ∀ A ∈ H, x ∈ A

theorem slice_exists (hc : SupClosed (↑D : Set (Finset α))) (hi : x ∈ ground D)
    (hs : degree D x < D.card) : ∃ G H, Slice D G H x ∧ H.card = degree D x := by
  let G := D.filter fun A => x ∉ A
  let H := D.filter fun A => x ∈ A
  have hv : H.card + G.card = D.card :=
    card_filter_add_card_filter_not (s := D) (fun A => x ∈ A)
  have hp : 0 < H.card := degree_pos.mpr hi
  change H.card < D.card at hs
  refine ⟨G, H, ⟨⟨mem_blocks.mpr ⟨filter_subset _ _, card_pos.mp (by omega), ?_⟩,
    mem_blocks.mpr ⟨filter_subset _ _, card_pos.mp hp, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, rfl⟩
  · intro A ha B hb
    obtain ⟨ha, hx⟩ := mem_filter.mp ha
    obtain ⟨hb, hy⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hc ha hb, fun h => (mem_union.mp h).elim hx hy⟩
  · intro A ha B hb
    obtain ⟨ha, hx⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hc ha (mem_filter.mp hb).1, mem_union_left _ hx⟩
  · exact disjoint_left.mpr fun _ hl hu => (mem_filter.mp hl).2 (mem_filter.mp hu).2
  · ext A
    simp only [G, H, mem_union, mem_filter]
    tauto
  · intro hx
    obtain ⟨A, ha, he⟩ := mem_ground.mp hx
    exact (mem_filter.mp ha).2 he
  · exact fun _ ha => (mem_filter.mp ha).2

theorem Slice.absorbs (h : Slice D G H x) (hc : SupClosed (↑D : Set (Finset α))) :
    D ⊻ H = H := by
  apply Subset.antisymm
  · intro R hr
    obtain ⟨A, ha, B, hb, rfl⟩ := mem_sups.mp hr
    have hu : A ∪ B ∈ D := hc ha ((mem_blocks.mp h.right).1 hb)
    rw [← h.cover, mem_union] at hu
    exact hu.resolve_left fun hh =>
      h.lower (mem_subset_ground hh (mem_union_right _ (h.upper _ hb)))
  · intro R hr
    exact mem_sups.mpr ⟨R, (mem_blocks.mp h.right).1 hr, R, hr, sup_idem R⟩

theorem split_pieces (hc : SupClosed (↑F : Set (Finset α))) (hi : x ∈ ground F)
    (hs : 2 * degree F x < F.card) :
    ∃ G H, Pieces F G H ∧ H.card < G.card ∧ G ⊻ H ⊆ H := by
  obtain ⟨G, H, h, hh⟩ := slice_exists hc hi (by omega)
  have he := h.add
  refine ⟨G, H, h.toPieces, by omega, ?_⟩
  exact (sups_subset (mem_blocks.mp h.left).1 (Subset.rfl : H ⊆ H)).trans
    (h.absorbs hc).le

theorem negative_minimum (hc : SupClosed (↑F : Set (Finset α))) (hi : x ∈ ground F)
    (hs : 2 * degree F x < F.card) :
    ∃ w, Minimum F w ∧ form F w w < 0 := by
  obtain ⟨G, H, h, hlt, hu⟩ := split_pieces hc hi hs
  obtain ⟨w, hw⟩ := minimize h.test
  refine ⟨w, hw, lt_of_le_of_lt (hw.minimal _ h.test) ?_⟩
  rw [h.cost]
  exact mul_neg_of_pos_of_neg (by norm_num)
    (kernel_neg (mem_blocks.mp h.left).2.1 (mem_blocks.mp h.right).2.1 hlt hu)

end Mixture

end Frankl
