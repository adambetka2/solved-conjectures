module

public import Conway99.SignMoments

@[expose] public section
set_option autoImplicit false

namespace Conway99.Shift

open Finset Matrix Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {P N : Finset V} {a : ℤ} {f g : V → ℤ} {x y : V}

lemma neutral_floor (h : G.IsSRGWith 99 14 1 2) (p : Charged G 0 g)
    (r : g ≠ 0) : 14 ≤ ∑ i, g i ^ 2 := by
  by_contra! m
  have n : ∑ i, (-g) i ^ 2 < 7*(-(0:ℤ)) + 18 := by
    simp only [Pi.neg_apply, neg_sq]
    omega
  obtain ⟨P,N,s⟩ := unit_sides (g := g) fun i => by
    have := p.neg.upper h n i
    simp only [Pi.neg_apply] at this
    exact ⟨by omega, p.upper h (by omega) i⟩
  obtain ⟨a,b⟩ := s.sizes p h
  have z : 0 < ∑ i, g i ^ 2 := by
    change 0 < Transport.energy g
    exact lt_of_le_of_ne (Transport.energy_nonneg g) (Ne.symm (mt Transport.energy_zero.mp r))
  have w := s.wedge p h
  have d : 1 ≤ (N.card : ℤ) := by omega
  have u : (N.card : ℤ) ≤ 6 := by omega
  nlinarith [mass_nonneg (G := G) P P, mass_nonneg (G := G) N N]

lemma one_unit (h : G.IsSRGWith 99 14 1 2) (p : Charged G 1 g)
    (m : ∑ i, g i ^ 2 < 23) (i : V) : -1 ≤ g i ∧ g i ≤ 1 := by
  refine ⟨?_, p.upper h (by omega) i⟩
  by_contra! e
  have z : g - column G i ≠ 0 := by
    intro w
    rw [sub_eq_zero.mp w, column_energy h] at m
    omega
  have b := neutral_floor h (p.sub (column_charge h i)) z
  simp only [Pi.sub_apply, p.sub_energy h] at b
  omega

lemma one_floor (h : G.IsSRGWith 99 14 1 2) (p : Charged G 1 g) :
    21 ≤ ∑ i, g i ^ 2 := by
  by_contra! m
  obtain ⟨P,N,s⟩ := unit_sides (one_unit h p (by omega))
  obtain ⟨a,b⟩ := s.sizes p h
  have w := s.wedge p h
  have u : (N.card : ℤ) ≤ 4 := by omega
  have d : 0 ≤ (N.card : ℤ) := by positivity
  nlinarith [mass_nonneg (G := G) P P, mass_nonneg (G := G) N N]

lemma neutral_entry (h : G.IsSRGWith 99 14 1 2) (p : Charged G 0 g)
    (m : ∑ i, g i ^ 2 < 26) (i : V) : -1 ≤ g i := by
  have c := (p.sub (column_charge h i)).neg
  have b := one_floor h c
  simp only [Pi.neg_apply, neg_sq, Pi.sub_apply, p.sub_energy h] at b
  omega

theorem short_neutral (h : G.IsSRGWith 99 14 1 2) (p : Charged G 0 g)
    (r : g ≠ 0) (m : ∑ i, g i ^ 2 < 26) :
    14 ≤ ∑ i, g i ^ 2 ∧ ∀ i, -1 ≤ g i ∧ g i ≤ 1 := by
  refine ⟨neutral_floor h p r, fun i => ⟨neutral_entry h p m i, ?_⟩⟩
  have k : Charged G 0 (-g) := by simpa using p.neg
  have e := neutral_entry h k (by simpa using m) i
  simp only [Pi.neg_apply] at e
  omega

lemma two_unit (h : G.IsSRGWith 99 14 1 2) (p : Charged G 2 g)
    (m : ∑ i, g i ^ 2 < 32) (i : V) : -1 ≤ g i ∧ g i ≤ 1 := by
  refine ⟨?_, p.upper h (by omega) i⟩
  have b := one_floor h (p.sub (column_charge h i))
  simp only [Pi.sub_apply, p.sub_energy h] at b
  omega

end Conway99.Shift
