module

public import Frankl.TwinLabels

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

variable {S T : Finset α} {D E H : Finset (Finset α)} {m n k i j : ℕ}

namespace Twin

variable {a b : α → ℕ} {u v : Bool}

def family (F : Finset (Finset α)) (T : Finset α) (k : ℕ) (a : α → ℕ) (u : Bool) :=
  (F ×ˢ range k).image (shift T k a u)

theorem mem_family {X : Finset ((α × Bool) ⊕ ℕ)} : X ∈ family F T k a u ↔
    ∃ A ∈ F, ∃ i < k, X = shift T k a u (A, i) := by
  constructor
  · intro hx
    obtain ⟨⟨A, i⟩, hi, rfl⟩ := mem_image.mp hx
    exact ⟨_, (mem_product.mp hi).1, _, mem_range.mp (mem_product.mp hi).2, rfl⟩
  · rintro ⟨A, ha, i, hi, rfl⟩
    exact mem_image.mpr ⟨_, mem_product.mpr ⟨ha, mem_range.mpr hi⟩, rfl⟩

theorem size (F : Finset (Finset α)) (T : Finset α) (k : ℕ) (a : α → ℕ) (u : Bool) :
    (family F T k a u).card = F.card * k := by
  rw [family, card_image_of_injOn (shift_inj _ _ _ _ _), card_product, card_range]

omit [DecidableEq α] in
theorem addend_mono (T : Finset α) (k : ℕ) (a : α → ℕ) (u : Bool) (h : i ≤ j) :
    addend T k a u j ⊆ addend T k a u i := by
  rintro (⟨x, b⟩ | y) hy
  · simp only [addend, inl_mem_disjSum, mem_product, mem_filter] at hy ⊢
    exact ⟨⟨hy.1.1, lt_of_le_of_lt h hy.1.2⟩, hy.2⟩
  · exact inr_mem_disjSum.mpr (label_mono _ _ h (inr_mem_disjSum.mp hy))

theorem shift_union (T : Finset α) (k : ℕ) (a : α → ℕ) (u : Bool) (A B : Finset α)
    (h : i ≤ j) : shift T k a u (A, i) ∪ shift T k a u (B, j) =
      shift T k a u (A ∪ B, i) := by
  simp only [shift, union_union_union_comm (double A) _ (double B), double_union,
    union_eq_left.mpr (addend_mono T k a u h)]

theorem closed (hc : SupClosed (↑F : Set (Finset α))) :
    SupClosed (↑(family F T k a u) : Set (Finset ((α × Bool) ⊕ ℕ))) := by
  intro X hx Y hy
  obtain ⟨A, ha, i, hi, rfl⟩ := mem_family.mp hx
  obtain ⟨B, hb, j, hj, rfl⟩ := mem_family.mp hy
  apply mem_family.mpr
  rcases Nat.le_total i j with hu | hu
  · exact ⟨_, hc ha hb, _, hi, shift_union _ _ _ _ A B hu⟩
  · exact ⟨_, hc hb ha, _, hj, (union_comm _ _).trans (shift_union _ _ _ _ B A hu)⟩

theorem unions (F G : Finset (Finset α)) (T : Finset α) (k : ℕ) (a b : α → ℕ) :
    (family F T k a true ⊻ family G T k b false).card ≤ (F ⊻ G).card * k^2 := by
  let f := fun p : Finset α × ℕ × ℕ => double p.1 ∪
    (addend T k a true p.2.1 ∪ addend T k b false p.2.2)
  let Y := (F ⊻ G) ×ˢ (range k ×ˢ range k)
  have he : Y.card = (F ⊻ G).card * k^2 := by simp [Y, sq]
  rw [← he]
  apply le_trans _ (card_image_le (s := Y) (f := f))
  apply card_le_card
  intro X hx
  obtain ⟨U, hu, V, hv, rfl⟩ := mem_sups.mp hx
  obtain ⟨A, ha, i, hi, rfl⟩ := mem_family.mp hu
  obtain ⟨B, hb, j, hj, rfl⟩ := mem_family.mp hv
  refine mem_image.mpr ⟨(A ∪ B, i, j), mem_product.mpr ⟨sup_mem_sups ha hb,
    mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr hj⟩⟩, ?_⟩
  simp only [f, shift, union_union_union_comm (double A) _ (double B), double_union]

end Twin

end Frankl
