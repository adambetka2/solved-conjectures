module

public import Frankl.TwinBalance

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

theorem Failure.refutes (h : Failure F G) : ¬ EqualCriterion.{u} := by
  intro hc
  obtain ⟨a, ha⟩ := adjust h.cap
  obtain ⟨b, hb⟩ := adjust (F := G) (G := F)
    (fun x => by rw [← h.size, Nat.add_comm]; exact h.cap x)
  rw [← h.size] at hb
  obtain ⟨n, hn⟩ := h.power_size _ (Nat.factorial_pos F.card)
  let D := copies F (n + 1)
  let E := copies G (n + 1)
  let T := ground D ∪ ground E
  have hd : D.Nonempty := by
    rw [← card_pos, copies_card]
    exact Nat.pow_pos (card_pos.mpr h.left)
  have he : E.Nonempty := by
    rw [← card_pos, copies_card]
    exact Nat.pow_pos (card_pos.mpr h.right)
  have hs : D.card = E.card := by rw [copies_card, copies_card, h.size]
  have hu := balance hd he (copies_closed h.first) (copies_closed h.second) hs
    (Subset.refl T) (Nat.factorial_pos F.card) (ha.power h.size n) (hb.power h.size.symm n)
  have hv := (hc _ _ _ hu).trans (unions _ _ _ _ _ _)
  rw [Twin.size] at hv
  exact hn.not_ge hv

end Twin

theorem EqualCriterion.cross (h : EqualCriterion.{u}) : CrossCriterion.{u} := by
  intro β _ D E hc
  by_contra! hgap
  exact (Twin.swap hc hgap).refutes h

theorem conjecture_iff_equal : Conjecture.{u} ↔ EqualCriterion.{u} :=
  ⟨fun h => h.pair.cross.equal, fun h => h.cross.absorption.conjecture⟩

end Frankl
