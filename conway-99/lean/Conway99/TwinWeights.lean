module

public import Conway99.TwinNeighbors

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport CornerForms TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

local notation "A" => G.adjMatrix ℚ
variable {X : Matrix V V ℚ}

theorem signed_not_two (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (s : ∀ i j, X i j = 0 ∨ X i j = 1 ∨ X i j = -1)
    (d : ∀ x, #{y | X x y = 1} = 2) : False := by
  obtain ⟨t,Y,u,b,e⟩ := twin_positive h p s d
  have a (i j : V) : (X * Y) i j * A j i = 0 := by
    obtain ⟨z,_,v,r⟩ := twin_row h p s d i
    by_cases q : G.Adj j i
    · have l : z ≠ j := by rintro rfl; exact v q.symm
      rw [twin_product s r,e,diagonal_apply_ne _ q.ne.symm,diagonal_apply_ne _ l,
        sub_zero,zero_mul]
    simp [_root_.SimpleGraph.adjMatrix_apply,q]
  have z := twin_obstruction G.isSymm_adjMatrix p.1.1 b (show A * X + X * A + X = 0 from p.2) a
  have v : (X * Y).trace = ∑ i, t i := by
    apply sum_congr rfl
    intro i _
    obtain ⟨x,l,_,r⟩ := twin_row h p s d i
    rw [diag_apply,twin_product s r,e,diagonal_apply_eq,diagonal_apply_ne _ l.symm,sub_zero]
  exact u.ne (z.symm.trans v)

theorem signed_zero_four (h : G.IsSRGWith 99 14 1 2) (p : X ∈ edgeKernel G)
    (s : ∀ i j, X i j = 0 ∨ X i j = 1 ∨ X i j = -1)
    {r : ℕ} (u : ∀ x, #{y | X x y = 1} = r) : r = 0 ∨ r = 4 := by
  rcases signed_degrees h p s u with t | t | t
  · exact Or.inl t
  · subst r
    exact (signed_not_two h p s u).elim
  exact Or.inr t

end Conway99.Correspondence
