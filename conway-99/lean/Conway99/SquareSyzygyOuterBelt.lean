module

public import Conway99.SquareSyzygyTenVertices

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

open Diagonal Rigidity TriangleForest
variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V}
variable {i j k l m a b c d e : V}

structure SquareSyzygyLink (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (a i b j c : V) : Prop where
  ab : b ∈ across G a
  ai : i ∈ across G a
  bi : i ∈ across G b
  ac : G.Adj a c
  aj : G.Adj a j
  ic : G.Adj i c
  ij : G.Adj i j

structure SquareSyzygyBelt (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (a b c d e i j k l m : V) : Prop where
  first : SquareSyzygyLink G a i b j c
  second : SquareSyzygyLink G b j c k d
  third : SquareSyzygyLink G c k d l e
  fourth : SquareSyzygyLink G d l e m a
  fifth : SquareSyzygyLink G e m a i b

variable (s : SquareSyzygyBelt G a b c d e i j k l m)

include s in
lemma SquareSyzygyBelt.turn :
    SquareSyzygyBelt G b c d e a j k l m i :=
  ⟨s.second,s.third,s.fourth,s.fifth,s.first⟩

include s in
lemma SquareSyzygyBelt.main : a ≠ b ∧ a ≠ c :=
  ⟨(mem_across.mp s.first.ab).1,s.first.ac.ne⟩

include s in
lemma SquareSyzygyBelt.side : i ≠ j ∧ i ≠ k :=
  ⟨s.first.ij.ne,fun t => (mem_across.mp s.third.ai).2 (t ▸ s.first.ic.symm)⟩

include s in
lemma SquareSyzygyBelt.auxiliary : i ∉ ({a,b,c,d,e} : Finset V) := by
  have v : i ≠ d := fun t => (mem_across.mp s.third.ab).2 (t ▸ s.first.ic.symm)
  simp [(mem_across.mp s.first.ai).1.symm,(mem_across.mp s.first.bi).1.symm,
    s.first.ic.ne,v,s.fifth.aj.ne.symm]

omit [Fintype V] in
lemma squareSyzygy_five_card
    (p : a ≠ b ∧ a ≠ c) (q : b ≠ c ∧ b ≠ d) (r : c ≠ d ∧ c ≠ e)
    (u : d ≠ e ∧ d ≠ a) (v : e ≠ a ∧ e ≠ b) :
    ({a,b,c,d,e} : Finset V).card = 5 := by
  rw [card_insert_of_notMem (by simp [p.1,p.2,u.2.symm,v.1.symm]),
    card_eq_four.mpr ⟨_,_,_,_,q.1,q.2,v.2.symm,r.1,r.2,u.1,rfl⟩]

end Conway99.Correspondence
