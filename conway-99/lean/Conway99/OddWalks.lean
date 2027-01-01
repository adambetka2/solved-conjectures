module

public import Conway99.OppositeSigns
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Matrix Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {W : Matrix V V ℤ} {x y z u v : V}

def oppositeGraph (G : _root_.SimpleGraph V) : _root_.SimpleGraph (V × V) where
  Adj a b := circuit G a.1 a.2 b.2 b.1
  symm := ⟨fun _ _ h => h.rot.rot.rot.rev⟩
  loopless := ⟨fun _ h => h.2.2.2.1.ne rfl⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma sign_along {M : Type*} [AddCommGroup M] (w : V × V → M)
    (p : ∀ ⦃i a j b⦄, circuit G i a j b → w (i,a) = -w (b,j))
    {a b : V × V} (t : (oppositeGraph G).Walk a b) :
    w a = if Even t.length then w b else -w b := by
  induction t with
  | nil => simp
  | @cons a v b h t ih =>
    have l : w a = - w v := p h
    rw [l,ih,_root_.SimpleGraph.Walk.length_cons]
    by_cases m : Even t.length <;> simp [m,Nat.even_add_one]

section
variable {U : Type*} {D : _root_.SimpleGraph U} {a b c : U}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma parity_step (m : D.Adj b c) :
    (∃ t : D.Walk a b, Even t.length) ↔ (∃ t : D.Walk a c, Odd t.length) := by
  constructor
  · rintro ⟨t,l⟩
    exact ⟨t.concat m,by rw [Nat.odd_iff,_root_.SimpleGraph.Walk.length_concat]
                         rw [Nat.even_iff] at l
                         omega⟩
  · rintro ⟨t,l⟩
    exact ⟨t.concat m.symm,by rw [_root_.SimpleGraph.Walk.length_concat,Nat.even_add_one,
                              Nat.not_even_iff_odd]; exact l⟩

end

theorem odd_return (h : G.IsSRGWith 99 14 1 2) (e : G.Adj x y) :
    ∃ w : (oppositeGraph G).Walk (x,y) (x,y), Odd w.length := by
  classical
  let D := oppositeGraph G
  let E (i j : V) := ∃ w : D.Walk (x,y) (i,j), Even w.length
  let O (i j : V) := ∃ w : D.Walk (x,y) (i,j), Odd w.length
  let W : Matrix V V ℤ := Matrix.of fun i j =>
    if G.Adj i j then (if E i j then 1 else 0) - (if O i j then 1 else 0) else 0
  have p : OppositeSigns G W := by
    refine ⟨fun {i j} n => by simp [W,n],fun {i a j b} c => ?_⟩
    have d : D.Adj (i,a) (b,j) := c
    have r : E i a ↔ O b j := parity_step d
    have s : E b j ↔ O i a := parity_step d.symm
    simp only [W,Matrix.of_apply,ite_eq_left c.2.2.1,ite_eq_left c.2.2.2.2.1.symm,r,s,
      neg_sub]
  have z := congrArg (fun M => M x y) (opposite_zero h p)
  by_contra q
  have r : E x y := ⟨.nil,by simp⟩
  have g : ¬O x y := q
  simp [W,e,g,r] at z

theorem opposite_torsion (h : G.IsSRGWith 99 14 1 2) {M : Type*} [AddCommGroup M]
    (w : V × V → M) (p : ∀ ⦃i a j b⦄, circuit G i a j b → w (i,a) = -w (b,j))
    (e : G.Adj x y) : w (x,y) + w (x,y) = 0 := by
  obtain ⟨t,ht⟩ := odd_return h e
  have r := sign_along w p t
  rw [ite_eq_right (Nat.not_even_iff_odd.mpr ht)] at r
  exact eq_neg_iff_add_eq_zero.mp r

end Conway99.Transport
