module

public import Conway99.SquareSyzygyOuterBelt

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

open Diagonal Rigidity TriangleForest
variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V}
variable {i j k l m a b c d e : V}

variable (s : SquareSyzygyBelt G a b c d e i j k l m)

include s in
lemma SquareSyzygyBelt.separate : Disjoint ({a,b,c,d,e} : Finset V) ({i,j,k,l,m} : Finset V) := by
  apply disjoint_left.mpr
  intro t p q
  simp only [mem_insert,mem_singleton] at q
  rcases q with rfl|rfl|rfl|rfl|rfl
  · exact s.auxiliary p
  · apply s.turn.auxiliary
    simp only [mem_insert,mem_singleton] at p ⊢
    tauto
  · apply s.turn.turn.auxiliary
    simp only [mem_insert,mem_singleton] at p ⊢
    tauto
  · apply s.turn.turn.turn.auxiliary
    simp only [mem_insert,mem_singleton] at p ⊢
    tauto
  · apply s.turn.turn.turn.turn.auxiliary
    simp only [mem_insert,mem_singleton] at p ⊢
    tauto

include s in
lemma SquareSyzygyBelt.ten : (({a,b,c,d,e} : Finset V) ∪ ({i,j,k,l,m} : Finset V)).card = 10 := by
  rw [card_union_of_disjoint s.separate,
    squareSyzygy_five_card s.main s.turn.main s.turn.turn.main s.turn.turn.turn.main
      s.turn.turn.turn.turn.main,
    squareSyzygy_five_card s.side s.turn.side s.turn.turn.side s.turn.turn.turn.side
      s.turn.turn.turn.turn.side]

lemma squareSyzygy_four_incident (u : Disjoint S T)
    (w : {b,c} ⊆ S) (v : {d,e} ⊆ T) (n : b ≠ c) (m : d ≠ e)
    (p : G.Adj a b) (q : G.Adj a c) (r : G.Adj a d) (t : G.Adj a e) :
    4 ≤ hit G (S ∪ T) a := by
  have b₁ : {b,c} ⊆ S ∩ G.neighborFinset a :=
    subset_inter w (insert_subset (by simpa using p) (singleton_subset_iff.mpr (by simpa using q)))
  have b₂ : {d,e} ⊆ T ∩ G.neighborFinset a :=
    subset_inter v (insert_subset (by simpa using r) (singleton_subset_iff.mpr (by simpa using t)))
  have y := card_le_card (union_subset_union b₁ b₂)
  rw [card_union_of_disjoint (u.mono w v),card_pair n,card_pair m,← union_inter_distrib_right] at y
  rw [hit_eq]
  omega

include s in
lemma SquareSyzygyBelt.local_degree :
    4 ≤ hit G (({a,b,c,d,e} : Finset V) ∪ ({i,j,k,l,m} : Finset V)) a ∧ 4 ≤ hit G (({a,b,c,d,e} : Finset V) ∪ ({i,j,k,l,m} : Finset V)) i := by
  constructor
  · exact squareSyzygy_four_incident s.separate (insert_subset (by simp) (singleton_subset_iff.mpr (by simp))) (insert_subset (by simp) (singleton_subset_iff.mpr (by simp))) s.turn.turn.main.1
      s.turn.side.2 s.first.ac s.fourth.ac.symm s.first.aj s.fourth.ic.symm
  exact squareSyzygy_four_incident s.separate (insert_subset (by simp) (singleton_subset_iff.mpr (by simp))) (insert_subset (by simp) (singleton_subset_iff.mpr (by simp))) s.turn.turn.main.2
    s.turn.turn.turn.turn.side.2.symm s.first.ic s.fifth.aj.symm s.first.ij s.fifth.ij.symm

end Conway99.Correspondence
