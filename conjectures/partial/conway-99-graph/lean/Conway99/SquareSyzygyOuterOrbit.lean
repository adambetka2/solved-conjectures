module

public import Conway99.SquareSyzygyBeltMinimum

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

variable {W : Type*} [Fintype W] [DecidableEq W] {B : _root_.SimpleGraph W} [DecidableRel B.Adj]
  {i j k x y z u v a b : W} {S T : Finset W}

local notation "N₀" => B.neighborFinset

open Diagonal Rigidity
variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {c : W → V} {f : W → W → V}

variable {d e l w m n p q j' a' u' b' v' : W} {y₀ : V}
variable (h : G.IsSRGWith 99 14 1 2)

structure SquareSyzygyOrbit (B : _root_.SimpleGraph W) [DecidableRel B.Adj]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (f : W → W → V) : Prop where
  degree (x : W) : (B.neighborFinset x).card = 3
  mirror {x a : W} : B.Adj x a → f x a = f a x
  separate {x a b : W} : B.Adj x a → B.Adj a b → x ≠ b → f a b ∈ across G (f x a)
  cross {x a b z : W} : B.Adj x a → B.Adj a b → x ≠ b → B.Adj b z → a ≠ z →
    G.Adj (f x a) (f b z)

variable (r : SquareSyzygyOrbit B G f)
  (p₁ : SquareSyzygyRing B x a b z i)

include r in
omit [DecidableEq W] in
lemma SquareSyzygyOrbit.no_triangle (m : B.Adj x a) (n : B.Adj a b) :
    ¬ B.Adj x b := by
  intro u
  have t := r.cross m n u.ne u.symm m.ne.symm
  exact (mem_across.mp (r.separate u.symm m n.ne.symm)).2 t.symm

include r in
lemma SquareSyzygyOrbit.third (x a b : W) :
    ∃ i, B.Adj a i ∧ x ≠ i ∧ b ≠ i := by
  have v : ¬ (N₀) a ⊆ {x,b} := by
    intro m
    have y := (card_le_card m).trans (card_insert_le x {b})
    rw [r.degree,card_singleton] at y
    omega
  obtain ⟨i,u,l⟩ := not_subset.mp v
  rw [mem_insert,mem_singleton,not_or] at l
  exact ⟨i,(_root_.SimpleGraph.mem_neighborFinset _ _ _).mp u,Ne.symm l.1,Ne.symm l.2⟩

include r p₁ in
omit [DecidableEq W] in
lemma SquareSyzygyOrbit.ring_ne : x ≠ b :=
  fun l => r.no_triangle p₁.bz p₁.zi (by rw [← l]; exact p₁.ix.symm)

include r in
omit [DecidableEq W] in
lemma SquareSyzygyOrbit.link (l : B.Adj x a) (m : B.Adj a b) (n : B.Adj b z)
    (u : x ≠ b) (v : a ≠ z) (p : B.Adj a i) (q : B.Adj b j)
    (t : x ≠ i) (e : b ≠ i) (g : a ≠ j) :
    SquareSyzygyLink G (f x a) (f a i) (f a b) (f b j) (f b z) := by
  refine ⟨r.separate l m u,r.separate l p t,?_,r.cross l m u n v,
    r.cross l m u q g,?_,?_⟩
  · rw [r.mirror m]
    exact r.separate m.symm p e
  · rw [r.mirror p]
    exact r.cross p.symm m e.symm n v
  rw [r.mirror p]
  exact r.cross p.symm m e.symm q g

end Conway99.Correspondence
