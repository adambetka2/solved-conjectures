module

public import Conway99.TwinSupport
public import Conway99.SignedDegrees

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "A" => G.adjMatrix ℚ
variable {X Y : Matrix V V ℚ}

theorem twin_row (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (s : ∀ i j, X i j = 0 ∨ X i j = 1 ∨ X i j = -1)
    (d : ∀ x, #{y | X x y = 1} = 2) (x : V) :
    ∃ z, x ≠ z ∧ ¬G.Adj x z ∧ ∀ y, X x y = -1 ↔ X z y = 1 := by
  have n : #{y | X x y = -1} = 2 := by
    simpa [d] using (signed_neighbors h p s x x).symm
  obtain ⟨a,b,t,v⟩ := card_eq_two.mp n
  have j (y : V) : X x y = -1 ↔ y ∈ ({a,b} : Finset V) := by
    rw [← v,mem_filter]
    simp
  have u := (j a).mpr (by simp)
  have w := (j b).mpr (by simp)
  have r : x ∈ ({y | X a y = -1 ∧ X b y = -1} : Finset V) := by
    exact mem_filter.mpr ⟨mem_univ _,(p.1.1.apply x a).trans u,(p.1.1.apply x b).trans w⟩
  have k : 0 < #{y | X a y = -1 ∧ X b y = -1} := card_pos.mpr ⟨x,r⟩
  rw [← signed_neighbors h p s a b] at k
  obtain ⟨z,zp⟩ := card_pos.mp k
  obtain ⟨za,zb⟩ := (mem_filter.mp zp).2
  have f := (p.1.1.apply a z).trans za
  have g := (p.1.1.apply b z).trans zb
  have yz : ({a,b} : Finset V) = ({y | X z y = 1} : Finset V) := by
    apply eq_of_subset_of_card_le
    · intro y m
      simp only [mem_insert,mem_singleton] at m
      exact mem_filter.mpr ⟨mem_univ _,m.elim (fun q => q ▸ f) (fun q => q ▸ g)⟩
    rw [d,card_pair t]
  have e (i l : V) (q : X i l ≠ 0) : G.Adj i l := by
    by_contra v
    exact q (edge_off h p v)
  refine ⟨z,fun c => ?_,fun c => ?_,fun y => ?_⟩
  · subst z
    linarith
  · exact t (Diagonal.unique h c (e x a (by linarith)) (e z a (by linarith))
      (e x b (by linarith)) (e z b (by linarith)))
  rw [j,yz,mem_filter]
  simp

omit [DecidableEq V] in
lemma twin_product (s : ∀ i j, X i j = 0 ∨ X i j = 1 ∨ X i j = -1)
    {x z : V} (r : ∀ y, X x y = -1 ↔ X z y = 1) (Y : Matrix V V ℚ) (j : V) :
    (X * Y) x j = (positivePart X * Y) x j - (positivePart X * Y) z j := by
  rw [Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply,← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  rw [← sub_mul]
  congr 1
  have q := r y
  simp only [positivePart,squared,Matrix.smul_apply,Matrix.add_apply,Matrix.of_apply,smul_eq_mul]
  rcases s x y with a|a|a <;> rcases s z y with b|b|b <;>
    norm_num [a,b] at q <;> norm_num [a,b]

theorem twin_positive (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (s : ∀ i j, X i j = 0 ∨ X i j = 1 ∨ X i j = -1)
    (d : ∀ x, #{y | X x y = 1} = 2) :
    ∃ (t : V → ℚ) (Y : Matrix V V ℚ), 0 < ∑ x, t x ∧ Y.IsSymm ∧ positivePart X * Y = diagonal t := by
  let H : _root_.SimpleGraph V :=
    { Adj := fun i j => X i j = 1
      symm := ⟨fun i j a => (p.1.1.apply i j).trans a⟩
      loopless := ⟨fun i a => zero_ne_one ((edge_diagonal h p i).1.symm.trans a)⟩ }
  let dec : DecidableRel H.Adj := fun i j => inferInstanceAs (Decidable (X i j = 1))
  have b (x : V) : #(H.neighborFinset x) = 2 := by
    rw [← d x]
    congr 1
    ext y
    simp [H]
  have k : positivePart X = H.adjMatrix ℚ := by
    ext i j
    rcases s i j with u|u|u <;>
      norm_num [positivePart,squared,_root_.SimpleGraph.adjMatrix_apply,H,u]
  rw [k]
  exact twin_block b (by rw [h.card]; decide)

end Conway99.Correspondence
