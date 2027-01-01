module

public import Conway99.ZeroNeighbors
public import Conway99.FirstShift

@[expose] public section
set_option autoImplicit false

namespace Conway99.Shift

open Finset Matrix Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {P N : Finset V} {a : ℤ} {f g : V → ℤ} {x y : V}

open Transport

lemma Sides.no_single (s : Sides g P N) (p : Charged G 2 g)
    (h : G.IsSRGWith 99 14 1 2) (c : N.card = 1) : False := by
  obtain ⟨x,rfl⟩ := card_eq_one.mp c
  have n : x ∈ ({x} : Finset V) := mem_singleton_self _
  have t := s.row p x
  rw [s.neg n] at t
  have t' : hit G {x} x = 0 := by simp [hit,edge]
  have z : ∃ y ∈ G.neighborFinset x, y ∉ P := by
    by_contra! r
    have d : P.filter (G.Adj x) = G.neighborFinset x := by
      ext i
      simp only [mem_filter,_root_.SimpleGraph.mem_neighborFinset]
      exact ⟨fun a => a.2, fun e => ⟨r i (by simpa using e),e⟩⟩
    rw [hit_card G P,d,_root_.SimpleGraph.card_neighborFinset_eq_degree,h.regular] at t
    omega
  obtain ⟨y,e,b⟩ := z
  have xy : G.Adj x y := by simpa using e
  obtain ⟨i,m,j,k,d,f⟩ := s.forced_touch p h xy n b (by simpa using xy.ne.symm)
  obtain ⟨l,u,v⟩ := (s.touch p m).mp ⟨k,d,f⟩
  obtain ⟨w,a,q⟩ := (s.touch p u).mpr ⟨i,m,v.symm⟩
  rw [mem_singleton] at d a
  subst k w
  obtain ⟨_,_,_,uniq⟩ := one_parent h f
  have a' : y = l := (uniq y j.symm xy).trans (uniq l v q.symm).symm
  exact b (a'.symm ▸ u)

lemma Sides.two_indep (s : Sides g P N) (p : Charged G 2 g)
    (h : G.IsSRGWith 99 14 1 2) (c : N.card = 2) : G.IsIndepSet N := by
  intro x a y b d e
  have u : ∀ i ∈ N, i = x ∨ i = y := by
    have f : ({x,y} : Finset V) = N :=
      eq_of_subset_of_card_le (insert_subset a (singleton_subset_iff.mpr b))
        (by simp [c,d])
    simp [← f]
  obtain ⟨z,xz,yz,_⟩ := one_parent h e
  have zN : z ∉ N := fun t => (u z t).elim xz.ne.symm yz.ne.symm
  have r : ∀ i ∈ P, G.Adj z i → ¬∃ j ∈ N, G.Adj i j := by
    rintro i m w ⟨j,l,n⟩
    rcases u j l with h'|h' <;> subst j
    · obtain ⟨_,_,_,q⟩ := one_parent h xz
      have j' := (q i n.symm w).trans (q y e yz.symm).symm
      exact disjoint_left.mp s.1 m (j'.symm ▸ b)
    · obtain ⟨_,_,_,q⟩ := one_parent h yz
      have j' := (q i n.symm w).trans (q x e.symm xz.symm).symm
      exact disjoint_left.mp s.1 m (j'.symm ▸ a)
  by_cases zP : z ∈ P
  · obtain ⟨i,m,w⟩ := (s.touch p zP).mp ⟨x,a,xz.symm⟩
    exact r i m w ((s.touch p m).mpr ⟨z,zP,w.symm⟩)
  obtain ⟨i,m,w,q⟩ := s.forced_touch p h xz a zP zN
  exact r i m w q

theorem short_two (h : G.IsSRGWith 99 14 1 2) (p : Charged G 2 g)
    (m : ∑ i, g i ^ 2 < 32) :
    (∑ i, g i ^ 2) ≠ 24 ∧ ∀ i, -1 ≤ g i ∧ g i ≤ 1 := by
  have u := two_unit h p m
  refine ⟨?_,u⟩
  intro e
  obtain ⟨P,N,s⟩ := unit_sides u
  obtain ⟨a,b⟩ := s.sizes p h
  exact s.no_single p h (by omega)

lemma below_two (h : G.IsSRGWith 99 14 1 2) (p : Charged G 2 g)
    (m : ∑ i, g i ^ 2 < 28) : ∃ P N : Finset V, Sides g P N ∧ pattern G 2 P N := by
  obtain ⟨P,N,s⟩ := unit_sides (two_unit h p (by omega))
  obtain ⟨a,b⟩ := s.sizes p h
  have t := (short_two h p (by omega)).1
  refine ⟨P,N,s,.inr ⟨rfl,?_⟩⟩
  by_cases d : N.card = 2
  · exact .inr ⟨by omega,d,s.two_indep p h d⟩
  have z : N = ∅ := card_eq_zero.mp (by omega)
  have dP : P.card = 22 := by omega
  have u := (s.balance p).1
  subst N
  simp [mass,hit] at u
  exact .inl ⟨dP,rfl,zero_indep u.symm⟩

end Conway99.Shift
