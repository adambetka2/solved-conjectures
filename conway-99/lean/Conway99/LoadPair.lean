module

public import Conway99.LoadLevels

@[expose] public section
set_option autoImplicit false

namespace Conway99.Transport

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]

variable {d : V → ℤ} {x y : V}

def pulse (x y i : V) := mark {x} i - mark {y} i

lemma load_two (h : G.IsSRGWith 99 14 1 2)
    (l : ∀ i, d x ≤ d i) (u : ∀ i, d i ≤ d y)
    (ev : ∀ i, 2 ∣ d i) (div : 3 ∣ ∑ i, d i) (g : d y = d x + 2) :
    144 ≤ variation G d := by
  obtain ⟨p,q⟩ := below_proper (d := d) h (le_refl (d x)) (show d x < d y by omega)
  have c := sum_levels h l u
  rw [g,pair_interval,below_pair ev (ev x)] at c
  have b := (variation_cut h p q).2.2 (by omega) (by omega)
  have a := variation_levels G l u
  rw [g,pair_interval,below_pair ev (ev x)] at a
  omega

lemma load_four (h : G.IsSRGWith 99 14 1 2)
    (l : ∀ i, d x ≤ d i) (u : ∀ i, d i ≤ d y)
    (ev : ∀ i, 2 ∣ d i) (div : 3 ∣ ∑ i, d i) (g : d y = d x + 4)
    (v : variation G d < 144) :
    ∀ i, d i = d x + 2 + 2 * pulse y x i := by
  obtain ⟨p,q⟩ := below_proper (d := d) h (le_refl (d x)) (show d x < d y by omega)
  obtain ⟨r,s⟩ := below_proper (d := d) h (show d x ≤ d x + 2 by omega) (show d x + 2 < d y by omega)
  have m : (below d (d x)).card ≤ (below d (d x + 2)).card := by
    refine card_le_card fun i hi => below_iff.mpr ?_
    have := below_iff.mp hi
    omega
  have e : 2 ∣ d x + 2 := by have := ev x; omega
  have c := sum_levels h l u
  have a := variation_levels G l u
  rw [g,four_interval,below_pair ev (ev x),below_pair ev e] at c a
  obtain ⟨t,t',_⟩ := variation_cut h p q
  obtain ⟨w,w',_⟩ := variation_cut h r s
  have z : (below d (d x)).card = 1 ∧ (below d (d x+2)).card = 98 := by omega
  have a₁ : below d (d x) = {x} := by
    obtain ⟨i,hi⟩ := card_eq_one.mp z.1
    have xi := below_iff.mpr (le_refl (d x))
    rw [hi,mem_singleton] at xi
    rwa [← xi] at hi
  have a₂ : (below d (d x + 2))ᶜ = {y} := by
    obtain ⟨i,hi⟩ := card_eq_one.mp (show (below d (d x+2))ᶜ.card = 1 by
      rw [card_compl,h.card,z.2])
    have yi : y ∈ (below d (d x + 2))ᶜ := by rw [mem_compl,below_iff]; omega
    rw [hi,mem_singleton] at yi
    rwa [yi]
  intro i
  have L := l i
  have U := u i
  have E := ev i
  have F := ev x
  have p' : i ∈ ({x} : Finset V) ↔ d i ≤ d x := by rw [← a₁,below_iff]
  have q' : i ∈ ({y} : Finset V) ↔ ¬d i ≤ d x + 2 := by rw [← a₂,mem_compl,below_iff]
  simp only [pulse,mark,p',q']
  split_ifs <;> omega

theorem load_pair (h : G.IsSRGWith 99 14 1 2)
    (ev : ∀ i, 2 ∣ d i) (div : 3 ∣ ∑ i, d i) (v : variation G d < 144) :
    (∃ c, ∀ i, d i = c) ∨ ∃ a b : V, a ≠ b ∧ ∃ c, ∀ i, d i = c + 2 * pulse a b i := by
  have n : Nonempty V := Fintype.card_pos_iff.mp (by rw [h.card]; decide)
  obtain ⟨x,_,a⟩ := exists_min_image univ d univ_nonempty
  obtain ⟨y,_,b⟩ := exists_max_image univ d univ_nonempty
  have l (i : V) := a i (mem_univ i)
  have u (i : V) := b i (mem_univ i)
  have e := variation_span h l u
  have i := ev x
  have j := ev y
  have k := l y
  by_cases z : d y = d x
  · exact Or.inl ⟨d x,fun w => le_antisymm ((u w).trans_eq z) (l w)⟩
  have g : d y = d x + 4 := by
    by_contra ng
    exact v.not_ge (load_two h l u ev div (by omega))
  exact Or.inr ⟨y,x,fun eq => z (congrArg d eq),d x + 2,load_four h l u ev div g v⟩

end Conway99.Transport
