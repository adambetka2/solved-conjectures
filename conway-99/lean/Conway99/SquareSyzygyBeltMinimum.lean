module

public import Conway99.SquareSyzygyBeltIncidence

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module Transport

open Diagonal Rigidity TriangleForest
variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V}
variable {i j k l m a b c d e : V}

variable (s : SquareSyzygyBelt G a b c d e i j k l m)

omit [Fintype V] in
lemma squareSyzygy_rotate_five (a b c d e : V) :
    ({b,c,d,e,a} : Finset V) = {a,b,c,d,e} := by
  ext
  simp only [mem_insert,mem_singleton]
  tauto

include s in
theorem SquareSyzygyBelt.degree :
    ∀ x ∈ ({a,b,c,d,e} ∪ {i,j,k,l,m} : Finset V),
    4 ≤ hit G ({a,b,c,d,e} ∪ {i,j,k,l,m}) x := by
  have t := s.local_degree
  have u := s.turn.local_degree
  have v := s.turn.turn.local_degree
  have w := s.turn.turn.turn.local_degree
  have y := s.turn.turn.turn.turn.local_degree
  rw [squareSyzygy_rotate_five d,squareSyzygy_rotate_five l] at y
  rw [squareSyzygy_rotate_five c,squareSyzygy_rotate_five k] at w y
  rw [squareSyzygy_rotate_five b,squareSyzygy_rotate_five j] at v w y
  rw [squareSyzygy_rotate_five a,squareSyzygy_rotate_five i] at u v w y
  intro x p
  simp only [mem_union,mem_insert,mem_singleton] at p
  rcases p with (rfl|rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl)
  · exact t.1
  · exact u.1
  · exact v.1
  · exact w.1
  · exact y.1
  · exact t.2
  · exact u.2
  · exact v.2
  · exact w.2
  exact y.2

include s in
theorem SquareSyzygyBelt.impossible (h : G.IsSRGWith 99 14 1 2) : False := by
  have b := squareSyzygy_ten_vertices h s.ten
  have q := sum_le_sum s.degree
  rw [sum_const,nsmul_eq_mul,s.ten] at q
  omega

end Conway99.Correspondence
