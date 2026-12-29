module

public import Frankl.TripleBalance

@[expose] public section

open scoped FinsetFamily
open Finset

namespace Frankl

namespace TripleTags


def allBits := (univ : Finset I).powerset

def dense := allBits.filter (fun Y => 10 ≤ Y.card)

def labels := low ×ˢ range 8

def output (p : ℕ × ℕ) (Y : Finset I) (M : Finset (Finset I)) : Finset Point :=
  (Twin.label 8 true p.1 ∪ Twin.label 8 false p.2).disjSum (Y.disjSum M)

def full := allBits.image fun Y => (range 8).disjSum (Y.disjSum triples)

def broad := full ∪ labels.biUnion fun p =>
  allBits.biUnion fun Y => Y.powerset.image fun M => output p Y (hit M)

def scarce := full ∪ labels.biUnion fun p => dense.image fun Y => output p Y triples

theorem all_size : allBits.card = 4096 := by
  rw [allBits, card_powerset, card_univ]
  rfl

theorem dense_size : dense.card = 79 := by
  rw [dense, card_filter, allBits, sum_powerset_apply_card (fun n => if 10 ≤ n then 1 else 0),
    card_univ, Fintype.card_fin]
  decide +kernel

theorem total_size : ∑ Y ∈ allBits, Y.powerset.card = 531441 := by
  simp only [card_powerset, allBits]
  rw [sum_powerset_apply_card (fun n => 2^n), card_univ, Fintype.card_fin]
  decide +kernel

theorem label_size : labels.card = 56 := by
  rw [labels, card_product, low_size, card_range]

attribute [local irreducible] full broad scarce dense labels allBits

theorem full_size : full.card ≤ 4096 := by
  unfold full
  exact card_image_le.trans all_size.le

theorem broad_size : broad.card ≤ 4096 + 56 * 531441 := by
  unfold broad
  refine (card_union_le _ _).trans (Nat.add_le_add full_size (card_biUnion_le.trans ?_))
  rw [← label_size, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun p _ => card_biUnion_le.trans
    ((sum_le_sum fun Y _ => card_image_le).trans total_size.le)

theorem scarce_size : scarce.card ≤ 4096 + 56 * 79 := by
  unfold scarce
  refine (card_union_le _ _).trans (Nat.add_le_add full_size (card_biUnion_le.trans ?_))
  rw [← label_size, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun p _ => card_image_le.trans dense_size.le

end TripleTags

end Frankl
