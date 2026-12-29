module

public import Frankl.Frame

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {β : Type u} [DecidableEq β] {T : Finset (Finset β)} {B : Finset (Finset α)}
  {k c : ℕ}

theorem Margin.enlarge (h : Margin F k) (hk : 0 < k) (hs : 4 * k * G.card ≤ F.card) :
    Margin (F ∪ G) (2 * k) := by
  intro x
  have hd : degree (F ∪ G) x ≤ degree F x + G.card := by
    unfold degree
    rw [filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add_left (card_filter_le _ _) _)
  have he := Nat.mul_le_mul_left (4 * k) hd
  rw [Nat.mul_add] at he
  have ha := Nat.mul_le_mul_left 2 (h x)
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc 2 2, ← Nat.mul_assoc] at ha
  have hb : F.card ≤ (F ∪ G).card := card_le_card subset_union_left
  have hc := Nat.mul_le_mul_left (2 * k - 1) hb
  rw [Nat.sub_mul, Nat.sub_mul, Nat.one_mul, Nat.one_mul] at hc
  have hf := Nat.mul_le_mul_right F.card (show 1 ≤ 2 * k by omega)
  have hu := Nat.mul_le_mul_right (F ∪ G).card (show 1 ≤ 2 * k by omega)
  rw [Nat.one_mul] at hf hu
  rw [← Nat.mul_assoc 2 2]
  rw [show 2 * 2 = 4 from rfl] at ha ⊢
  omega

structure BalancedCover (F G B : Finset (Finset α)) (k c : ℕ) : Prop where
  closed : SupClosed (↑F : Set (Finset α))
  whole : SupClosed (↑G : Set (Finset α))
  sub : F ⊆ G
  margin : Margin F k
  inside : B ⊆ G
  half : HalfOn B (ground G)
  cost : G.card ≤ c * F.card
  size : F.card ≤ B.card

theorem BalancedCover.budget (h : BalancedCover F G B k c) (ht : 8 * k * c ≤ T.card) :
    4 * k * (tensor G (frame T)).card ≤ (tensor F (tensor T T)).card := by
  rw [tensor_card, tensor_card, tensor_card]
  calc
    _ ≤ 4 * k * (c * F.card * (2 * T.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h.cost (frame_card _))
    _ = 8 * k * c * (F.card * T.card) := by ring
    _ ≤ T.card * (F.card * T.card) := Nat.mul_le_mul_right _ ht
    _ = _ := by ring

theorem BalancedCover.construct (h : BalancedCover F G B k c) (hk : 0 < k)
    (ht : 8 * k * c ≤ T.card) (hp : 1 < T.card)
    (hc : SupClosed (↑T : Set (Finset β))) (he : ∅ ∈ T) (hm : Margin T k) :
    SupClosed (↑(framed F G T) : Set (Finset (α ⊕ (β ⊕ β)))) ∧
    Margin (framed F G T) (2 * k) ∧
    tensor B (poles T) ⊆ framed F G T ∧
    HalfOn (tensor B (poles T)) (ground (framed F G T)) ∧
    F.card ≤ (framed F G T).card ∧
    (framed F G T).card ≤ T.card ^ 2 * (tensor B (poles T)).card := by
  have hn := ground_nonempty_of_card hp
  have hy : T.Nonempty := ⟨_, he⟩
  have hx := h.budget ht
  refine ⟨framed_closed h.closed h.whole h.sub hc hy,
    (h.margin.tensor (hm.tensor hm)).enlarge hk hx,
    (tensor_mono h.inside (poles_subset he)).trans subset_union_right,
    framed_half h.sub h.half (top_row hc hy) hn, ?_, ?_⟩
  · apply le_trans _ (card_le_card (show tensor F (tensor T T) ⊆ framed F G T from subset_union_left))
    rw [tensor_card, tensor_card]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
  · have hl := Nat.mul_le_mul_right (tensor G (frame T)).card (show 1 ≤ 4 * k by omega)
    rw [Nat.one_mul] at hl
    have hu := hl.trans hx
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add_left hu _).trans
    rw [tensor_card, tensor_card, tensor_card, poles_card hn]
    calc
      _ = T.card ^ 2 * (F.card * 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h.size)

end Frankl
