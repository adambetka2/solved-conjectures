module

public import Conway99.NeutralLength

@[expose] public section
set_option autoImplicit false

namespace Conway99.Shift

open Finset Matrix Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {P N : Finset V} {a : ℤ} {f g : V → ℤ} {x y : V}

lemma below_one (h : G.IsSRGWith 99 14 1 2) (p : Charged G 1 g)
    (m : ∑ i, g i ^ 2 < 23) : ∃ P N : Finset V, Sides g P N ∧ pattern G 1 P N := by
  obtain ⟨P,N,s⟩ := unit_sides (one_unit h p m)
  obtain ⟨a,b⟩ := s.sizes p h
  have t := one_floor h p
  have c : P.card = 16 := by omega
  have d : N.card = 5 := by omega
  have w := s.wedge p h
  obtain ⟨u,v⟩ := s.balance p
  rw [c,d] at w
  rw [c] at u
  rw [d] at v
  norm_num at w u v
  obtain ⟨k,hk⟩ := mass_even G P
  have z := mass_nonneg (G := G) P P
  exact ⟨P,N,s,.inl ⟨rfl,c,d,zero_indep (by omega),by omega⟩⟩

lemma at_one (h : G.IsSRGWith 99 14 1 2) (p : Charged G 1 g)
    (m : ∑ i, g i ^ 2 = 23) :
    (∃ P N : Finset V, Sides g P N ∧ P.card = 17 ∧ N.card = 6 ∧ mass G N N ≤ 2) ∨
    (∃ i : V, Charged G 0 (g - column G i) ∧
        (g = column G i ∨ ∑ j, (g j - column G i j) ^ 2 = 14)) := by
  by_cases r : ∀ i, -1 ≤ g i
  · obtain ⟨P,N,s⟩ := unit_sides fun i => And.intro (r i) (p.upper h (by omega) i)
    obtain ⟨a,b⟩ := s.sizes p h
    have c : P.card = 17 := by omega
    have d : N.card = 6 := by omega
    have w := s.wedge p h
    obtain ⟨u,v⟩ := s.balance p
    rw [c,d] at w
    rw [c] at u
    rw [d] at v
    norm_num at w u v
    obtain ⟨k,hk⟩ := mass_even G N
    exact .inl ⟨P,N,s,c,d,by omega⟩
  push Not at r
  obtain ⟨i,e⟩ := r
  have t : Charged G 0 (g - column G i) := p.sub (column_charge h i)
  refine .inr ⟨i,t,?_⟩
  by_cases z : g = column G i
  · exact .inl z
  have j := neutral_floor h t (mt sub_eq_zero.mp z)
  simp only [Pi.sub_apply, p.sub_energy h] at j
  right
  rw [p.sub_energy h]
  omega

end Conway99.Shift
