module

public import Frankl.Labels

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {r k : ℕ} {a : α → ℕ} {b : Bool}

def double (A : Finset α) : Finset ((α × Bool) ⊕ ℕ) :=
  (A ×ˢ univ).disjSum ∅

omit [DecidableEq α] in
theorem double_inj : Function.Injective (double (α := α)) := by
  intro A B he
  ext x
  simpa only [double, inl_mem_disjSum, mem_product, mem_univ, and_true] using
    (congrArg (fun S => Sum.inl (x, true) ∈ S) he).to_iff

theorem double_union (A B : Finset α) :
    double A ∪ double B = double (A ∪ B) := by
  ext (⟨x, b⟩ | j) <;> simp [double]

theorem double_closed (h : SupClosed (↑F : Set (Finset α))) :
    SupClosed (↑(F.image double) : Set (Finset ((α × Bool) ⊕ ℕ))) := by
  intro R hR S hS
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hR
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hS
  exact mem_image.mpr ⟨A ∪ B, h hA hB, (double_union A B).symm⟩

theorem Margin.double (h : Margin F k) (hk : 0 < k) : Margin (F.image Frankl.double) k := by
  rintro (⟨x, b⟩ | j) <;>
    rw [degree, filter_image, card_image_of_injective _ double_inj,
      card_image_of_injective _ double_inj]
  · simpa only [Frankl.double, inl_mem_disjSum, mem_product, mem_univ, and_true, degree]
      using h x
  · have hn := Nat.le_mul_of_pos_left F.card hk
    simp only [Frankl.double, inr_mem_disjSum, notMem_empty, filter_false, card_empty,
      Nat.mul_zero, Nat.zero_add]
    omega

def patch (F : Finset (Finset α)) (r : ℕ) (a : α → ℕ) (s : ℕ × Bool) :
    Finset ((α × Bool) ⊕ ℕ) :=
  ((ground F).filter (fun x => s.1 < a x) ×ˢ {s.2}).disjSum (flag r s)

def encode (F : Finset (Finset α)) (r : ℕ) (a : α → ℕ) (p : Finset α × (ℕ × Bool)) :
    Finset ((α × Bool) ⊕ ℕ) :=
  double p.1 ∪ patch F r a p.2

theorem encode_payload (F : Finset (Finset α)) (r : ℕ) (a : α → ℕ)
    (A : Finset α) (s : ℕ × Bool) (x : α) (b : Bool) :
    Sum.inl (x, b) ∈ encode F r a (A, s) ↔
      x ∈ A ∨ (x ∈ ground F ∧ s.1 < a x) ∧ b = s.2 := by
  simp only [encode, double, patch, mem_union, inl_mem_disjSum, mem_product,
    mem_filter, mem_singleton, mem_univ, and_true]

theorem encode_label (F : Finset (Finset α)) (r : ℕ) (a : α → ℕ)
    (A : Finset α) (s : ℕ × Bool) (j : ℕ) :
    Sum.inr j ∈ encode F r a (A, s) ↔ j ∈ flag r s := by
  simp only [encode, double, patch, mem_union, inr_mem_disjSum, notMem_empty, false_or]

theorem encode_inj (F : Finset (Finset α)) (r : ℕ) (a : α → ℕ) :
    Set.InjOn (encode F r a) ↑(F ×ˢ labels r) := by
  rintro ⟨A, s⟩ hs ⟨B, t⟩ ht he
  have he' : flag r s = flag r t := by
    ext j
    rw [← encode_label F r a A, ← encode_label F r a B, he]
  obtain rfl : s = t := flag_inj (mem_product.mp hs).2 (mem_product.mp ht).2 he'
  have hab : A = B := by
    ext x
    have ne : (!s.2) ≠ s.2 := by cases s.2 <;> decide
    simpa only [encode_payload, ne, and_false, or_false] using
      (congrArg (fun S => Sum.inl (x, !s.2) ∈ S) he).to_iff
  rw [hab]

def encoded (F : Finset (Finset α)) (r : ℕ) (a : α → ℕ) :=
  (F ×ˢ labels r).image (encode F r a)

theorem encoded_card (F : Finset (Finset α)) (r : ℕ) (a : α → ℕ) :
    (encoded F r a).card = F.card * (2 * r) := by
  rw [encoded, card_image_of_injOn (encode_inj _ _ _), card_product, labels_card]

end Frankl
