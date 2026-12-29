module

public import Frankl.Reduction

@[expose] public section

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

def Margin (F : Finset (Finset α)) (k : ℕ) : Prop :=
  ∀ x, 2 * k * degree F x + F.card ≤ k * F.card

def HalfOn (B : Finset (Finset α)) (S : Finset α) : Prop :=
  ∀ x ∈ S, 2 * degree B x = B.card

def BalancedSequence : Prop :=
  ∃ k c : ℕ, 0 < k ∧ 0 < c ∧ ∀ n : ℕ,
    ∃ (β : Type u) (_ : DecidableEq β) (G B : Finset (Finset β)),
      SupClosed (↑G : Set (Finset β)) ∧ (ground G).Nonempty ∧ Margin G k ∧
      B ⊆ G ∧ HalfOn B (ground G) ∧ n ≤ G.card ∧ G.card ≤ c * B.card

theorem Counterexample.margin (h : Counterexample F) : Margin F F.card := by
  intro y
  have he := Nat.mul_le_mul_right F.card (Nat.succ_le_iff.mpr (h.small y))
  simpa only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc,
    Nat.mul_left_comm, Nat.mul_comm] using he

theorem Margin.refutes {k : ℕ} (h : Margin F k) (hc : SupClosed (↑F : Set (Finset α)))
    (hne : (ground F).Nonempty) : ¬ Conjecture.{u} := by
  apply Counterexample.refutes (F := F)
  refine ⟨hc, hne, ?_⟩
  intro y
  by_contra! hle
  have ha := Nat.mul_le_mul_left k hle
  rw [← Nat.mul_assoc, Nat.mul_comm k 2] at ha
  have hp : 0 < F.card := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨A, hA, _⟩ := mem_ground.mp hx
    exact card_pos.mpr ⟨A, hA⟩
  have := h y
  omega

theorem BalancedSequence.refutes (h : BalancedSequence.{u}) : ¬ Conjecture.{u} := by
  obtain ⟨_, _, _, _, hh⟩ := h
  obtain ⟨β, inst, G, _, hc, hne, hm, _⟩ := hh 0
  exact hm.refutes hc hne

end Frankl
