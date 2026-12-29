module

public import Frankl.Assembly

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

variable {S T P Q : Finset α} {D E H : Finset (Finset α)}

variable {ι : Type u} [Fintype ι] {C : ι → Finset (Finset α)}

namespace Phase

variable {Z : ι → ι → ι → Finset (Finset α)} {m n : ℕ}

open scoped Classical

theorem assembled_size (C : ι → Finset (Finset α)) (Z : ι → ι → ι → Finset (Finset α)) :
    ∑ i, (C i).card ≤ (assembled C Z).card + Fintype.card ι * (doubles C).card := by
  let f := fun i => C i \ doubles C
  have hd : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint f := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro A ha hb
    exact (mem_sdiff.mp ha).2 <| mem_doubles.mpr ⟨i, j, hij,
      mem_sups.mpr ⟨A, (mem_sdiff.mp ha).1, A, (mem_sdiff.mp hb).1, sup_idem A⟩⟩
  have hs : univ.biUnion f ⊆ assembled C Z := by
    intro A ha
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp ha
    exact mem_assembled.mpr (.inl (.inl (mem_singles.mpr ⟨i, (mem_sdiff.mp hi).1⟩)))
  have ht := card_le_card hs
  rw [card_biUnion hd] at ht
  calc
    _ ≤ ∑ i, ((f i).card + (doubles C).card) := by
      refine sum_le_sum fun i _ => ?_
      have he := card_sdiff_add_card_inter (C i) (doubles C)
      exact he.symm.le.trans (Nat.add_le_add le_rfl (card_le_card inter_subset_right))
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul]
      exact Nat.add_le_add_right ht _

theorem assembled_degree (C : ι → Finset (Finset α)) (Z : ι → ι → ι → Finset (Finset α))
    (x : α) : degree (assembled C Z) x ≤
      (∑ i, degree (C i) x) + (doubles C).card + (triples Z).card := by
  unfold assembled degree singles
  rw [filter_union, filter_union, filter_biUnion]
  exact (card_union_le _ _).trans <| Nat.add_le_add
    ((card_union_le _ _).trans <| Nat.add_le_add card_biUnion_le (card_filter_le _ _))
    (card_filter_le _ _)

theorem union_cap (C : ι → Finset (Finset α)) {b : ℕ} (h : ∀ i, (C i).card ≤ b) :
    (univ.biUnion C).card ≤ Fintype.card ι * b := by
  refine card_biUnion_le.trans ?_
  simpa using sum_le_sum (s := univ) (g := fun _ => b) (fun i _ => h i)

theorem doubles_size (h : ∀ i j, i ≠ j → (C i ⊻ C j).card ≤ m) :
    (doubles C).card ≤ Fintype.card ι * (Fintype.card ι * m) := by
  refine union_cap _ fun i => union_cap _ fun j => ?_
  split
  · exact h i j (by assumption)
  simp

theorem triples_size (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → (Z i j k).card ≤ m) :
    (triples Z).card ≤ Fintype.card ι * (Fintype.card ι * (Fintype.card ι * m)) := by
  refine union_cap _ fun i => union_cap _ fun j => union_cap _ fun k => ?_
  split
  next hh => exact h i j k hh.1 hh.2.1 hh.2.2
  simp

theorem Separated.two (h : Separated C Z U m) : 2 ≤ m := by
  have hm := h.many
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < Fintype.card ι by omega) i
  have he := h.pair j i hj
  have hp := card_pos.mpr <| sups_nonempty.mpr ⟨h.inhabited j, h.inhabited i⟩
  omega

theorem Separated.doubles (h : Separated C Z U m) (n : ℕ) :
    (Phase.doubles (fun i => copies (C i) n)).card ≤
    Fintype.card ι * (Fintype.card ι * (m - 1) ^ n) := by
  refine doubles_size fun i j hij => ?_
  apply (card_le_card (power_sups (C i) (C j) n)).trans
  rw [copies_card]
  exact Nat.pow_le_pow_left (by have := h.pair i j hij; omega) _

theorem Separated.triples (h : Separated C Z U m) (n : ℕ) :
    (Phase.triples (fun i j k => copies (Z i j k) n)).card ≤
    Fintype.card ι * (Fintype.card ι * (Fintype.card ι * (m - 1) ^ n)) := by
  refine triples_size fun i j k hij hik hjk => ?_
  rw [copies_card]
  exact Nat.pow_le_pow_left (by have := h.high i j k hij hik hjk; omega) _

end Phase

end Frankl
