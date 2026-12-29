module

public import Frankl.Balanced

public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {β : Type u} [DecidableEq β] {H J : Finset (Finset β)}
  {k : ℕ}

def joinRows (p : Finset α × Finset β) : Finset (α ⊕ β) :=
  p.1.disjSum p.2

omit [DecidableEq α] [DecidableEq β] in
theorem joinRows_injective : Function.Injective (joinRows (α := α) (β := β)) := by
  intro p q he
  apply Prod.ext
  · ext a
    simpa [joinRows] using (congrArg (fun S => Sum.inl a ∈ S) he).to_iff
  · ext b
    simpa [joinRows] using (congrArg (fun S => Sum.inr b ∈ S) he).to_iff

theorem disjSum_union (A C : Finset α) (B D : Finset β) :
    A.disjSum B ∪ C.disjSum D = (A ∪ C).disjSum (B ∪ D) := by
  ext x
  cases x <;> simp

def tensor (F : Finset (Finset α)) (H : Finset (Finset β)) :
    Finset (Finset (α ⊕ β)) := (F ×ˢ H).image joinRows

theorem mem_tensor {R : Finset (α ⊕ β)} :
    R ∈ tensor F H ↔ ∃ A ∈ F, ∃ B ∈ H, R = A.disjSum B := by
  constructor
  · intro h
    obtain ⟨⟨A, B⟩, hAB, rfl⟩ := mem_image.mp h
    exact ⟨A, (mem_product.mp hAB).1, B, (mem_product.mp hAB).2, rfl⟩
  · rintro ⟨A, hA, B, hB, rfl⟩
    exact mem_image.mpr ⟨(A, B), mem_product.mpr ⟨hA, hB⟩, rfl⟩

theorem tensor_card (F : Finset (Finset α)) (H : Finset (Finset β)) :
    (tensor F H).card = F.card * H.card := by
  rw [tensor, card_image_of_injective _ joinRows_injective, card_product]

theorem tensor_left (F : Finset (Finset α)) (H : Finset (Finset β)) (x : α) :
    degree (tensor F H) (.inl x) = degree F x * H.card := by
  rw [degree, tensor, filter_image, card_image_of_injective _ joinRows_injective]
  simp only [joinRows, inl_mem_disjSum]
  rw [filter_product_left (fun A => x ∈ A), card_product, degree]

theorem tensor_right (F : Finset (Finset α)) (H : Finset (Finset β)) (y : β) :
    degree (tensor F H) (.inr y) = F.card * degree H y := by
  rw [degree, tensor, filter_image, card_image_of_injective _ joinRows_injective]
  simp only [joinRows, inr_mem_disjSum]
  rw [filter_product_right (fun A => y ∈ A), card_product, degree]

theorem tensor_mono (h : F ⊆ G) (h' : H ⊆ J) : tensor F H ⊆ tensor G J := by
  intro R hR
  obtain ⟨A, hA, B, hB, rfl⟩ := mem_tensor.mp hR
  exact mem_tensor.mpr ⟨A, h hA, B, h' hB, rfl⟩

theorem tensor_closed (h : SupClosed (↑F : Set (Finset α)))
    (h' : SupClosed (↑H : Set (Finset β))) :
    SupClosed (↑(tensor F H) : Set (Finset (α ⊕ β))) := by
  intro R hR S hS
  obtain ⟨A, hA, B, hB, rfl⟩ := mem_tensor.mp hR
  obtain ⟨C, hC, D, hD, rfl⟩ := mem_tensor.mp hS
  exact mem_tensor.mpr ⟨A ∪ C, h hA hC, B ∪ D, h' hB hD, disjSum_union A C B D⟩

theorem Margin.tensor (h : Margin F k) (h' : Margin H k) :
    Margin (Frankl.tensor F H) k := by
  rintro (a | b)
  · rw [tensor_card, tensor_left, ← Nat.mul_assoc, ← Nat.add_mul, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (h a)
  · rw [tensor_card, tensor_right]
    convert Nat.mul_le_mul_left F.card (h' b) using 1 <;> ring

theorem HalfOn.tensor {S : Finset α} {T : Finset β} (h : HalfOn F S) (h' : HalfOn H T) :
    HalfOn (Frankl.tensor F H) (S.disjSum T) := by
  rintro (a | b) hx
  · rw [tensor_card, tensor_left, ← Nat.mul_assoc, h a (inl_mem_disjSum.mp hx)]
  · rw [tensor_card, tensor_right, Nat.mul_left_comm, h' b (inr_mem_disjSum.mp hx)]

end Frankl
