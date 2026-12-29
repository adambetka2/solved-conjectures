module

public import Frankl.TwinCounts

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

theorem balance (hf : F.Nonempty) (hg : G.Nonempty) (hc : SupClosed (↑F : Set (Finset α)))
    (hd : SupClosed (↑G : Set (Finset α))) (he : F.card = G.card)
    (ht : ground F ∪ ground G ⊆ T) (hk : 0 < k) (ha : Adjust F G k a) (hb : Adjust G F k b) :
    EqualPair (family F T k a true) (family G T k b false) := by
  refine ⟨?_, ?_, closed hc, closed hd, ?_, ?_⟩
  · rw [← card_pos, size]
    exact Nat.mul_pos (card_pos.mpr hf) hk
  · rw [← card_pos, size]
    exact Nat.mul_pos (card_pos.mpr hg) hk
  · rw [size, size, he]
  · intro y hy
    have hu : y ∈ (T ×ˢ univ).disjSum (range k) :=
      union_subset (ground_bound (subset_union_left.trans ht))
        (ground_bound (subset_union_right.trans ht)) hy
    rw [size]
    rcases y with ⟨x, v⟩ | j
    · have hx := (mem_product.mp (inl_mem_disjSum.mp hu)).1
      rw [column _ _ _ hx (ha x).1, column _ _ _ hx (hb x).1]
      cases v
      · have ht' := (hb x).2
        simp only [Bool.false_eq_true, ite_false, ite_true, Nat.zero_mul, Nat.add_zero]
        rw [he, Nat.mul_comm G.card]
        rw [← ht', Nat.mul_add]
        ac_rfl
      · have ht' := (ha x).2
        simp only [Bool.true_eq_false, ite_false, ite_true, Nat.zero_mul, Nat.add_zero]
        rw [Nat.mul_comm F.card, ← ht', Nat.mul_add]
        ac_rfl
    · rw [label_degree, label_degree, he, ← Nat.mul_add,
        label_count (mem_range.mp (inr_mem_disjSum.mp hu))]

theorem Failure.power_size (h : Failure F G) (k : ℕ) (hk : 0 < k) :
    ∃ n : ℕ, (copies F (n+1) ⊻ copies G (n+1)).card * k^2 < (copies F (n+1)).card * k := by
  have hp := card_pos.mpr (h.left.sups h.right)
  have hs := h.small
  obtain ⟨n, hn⟩ := Phase.power_gap (m := F.card) (by omega) k
  have hh : k * (copies F (n+1) ⊻ copies G (n+1)).card < F.card ^ n := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hn
    refine le_trans (card_le_card (Phase.power_sups F G (n+1))) ?_
    rw [copies_card]
    exact Nat.pow_le_pow_left (by omega) _
  refine ⟨n, ?_⟩
  rw [sq, ← Nat.mul_assoc, Nat.mul_comm (copies F (n+1) ⊻ copies G (n+1)).card k, copies_card]
  exact Nat.mul_lt_mul_of_pos_right (hh.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))) hk

end Twin

end Frankl
