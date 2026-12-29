module

public import Frankl.AbsorbingPair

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

structure Failure (F G : Finset (Finset α)) : Prop where
  left : F.Nonempty
  right : G.Nonempty
  first : SupClosed (↑F : Set (Finset α))
  second : SupClosed (↑G : Set (Finset α))
  size : F.card = G.card
  cap : ∀ x, degree F x + degree G x ≤ F.card
  small : (F ⊻ G).card < F.card

theorem swap (h : CrossPair F G) (hg : (F ⊻ G).card^2 < F.card * G.card) :
    Failure (tensor F G) (tensor G F) := by
  refine ⟨Phase.tensor_holds h.left h.right, Phase.tensor_holds h.right h.left,
    tensor_closed h.first h.second, tensor_closed h.second h.first, ?_, ?_, ?_⟩
  · rw [tensor_card, tensor_card, Nat.mul_comm]
  · rintro (x | x)
    · rw [tensor_left, tensor_left, tensor_card, Nat.mul_comm (degree F x),
        Nat.mul_comm (degree G x)]
      exact h.cap x
    · rw [tensor_right, tensor_right, tensor_card, Nat.add_comm]
      exact h.cap x
  · rw [Phase.tensor_sups, tensor_card, tensor_card, sups_comm G F, ← sq]
    exact hg

def Adjust (F G : Finset (Finset α)) (k : ℕ) (a : α → ℕ) : Prop :=
  ∀ x, a x ≤ k ∧ k * (degree F x + degree G x) +
    a x * (F.card - degree F x) = k * F.card

theorem adjust (hc : ∀ x, degree F x + degree G x ≤ F.card) :
    ∃ a : α → ℕ, Adjust F G F.card.factorial a := by
  have ht (x : α) : ∃ t, t ≤ F.card.factorial ∧
      F.card.factorial * (degree F x + degree G x) +
      t * (F.card - degree F x) = F.card.factorial * F.card := by
    have hh := hc x
    by_cases hz : degree F x = F.card
    · exact ⟨0, Nat.zero_le _, by rw [show degree F x + degree G x = F.card by omega]; simp⟩
    obtain ⟨q, hq⟩ := Nat.dvd_factorial (show 0 < F.card - degree F x by omega)
      (Nat.sub_le F.card _)
    refine ⟨(F.card - (degree F x + degree G x)) * q, ?_, ?_⟩
    · rw [hq]
      exact Nat.mul_le_mul_right _ (by omega)
    · have he : (F.card - (degree F x + degree G x)) * q * (F.card - degree F x) =
          F.card.factorial * (F.card - (degree F x + degree G x)) := by rw [hq]; ring
      rw [he, ← Nat.mul_add, Nat.add_sub_of_le hh]
  choose a ha using ht
  exact ⟨a, ha⟩

theorem Adjust.power (h : Adjust F G k a) (hs : F.card = G.card) (n : ℕ) :
    Adjust (copies F (n+1)) (copies G (n+1)) k (fun x => a x.2) := by
  rintro ⟨i, x⟩
  obtain ⟨hl, he⟩ := h x
  refine ⟨hl, ?_⟩
  rw [copies_degree, copies_degree, Nat.add_sub_cancel, copies_card, pow_succ', ← hs,
    ← Nat.add_mul, ← Nat.sub_mul, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul, he,
    Nat.mul_assoc]
end Twin

end Frankl
