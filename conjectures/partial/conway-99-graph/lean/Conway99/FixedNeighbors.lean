module

public import Conway99.Involutions
public import Conway99.ParameterSets
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section FixedNeighbors

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem card_fixedNeighbors_modEq {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℕ}
    (hp : Nat.Prime p) (σ : SimpleGraph.Aut G) (hord : orderOf σ = p) {f : V} (hf : σ f = f) :
    (G.neighborFinset f).card ≡ (fixedNeighbors σ f).card [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  let g : {x : V // G.Adj f x} → {x : V // G.Adj f x} :=
    fun x => ⟨σ x.1, (adj_fixed_iff σ hf x.1).mpr x.2⟩
  have hiter : ∀ n : ℕ, ∀ x : {x : V // G.Adj f x}, (g^[n] x).1 = (σ ^ n) x.1 := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', pow_succ', SimpleGraph.Aut.mul_apply, ← ih]
  have hg : g^[p ^ 1] = id := by
    funext x
    apply Subtype.ext
    rw [pow_one, hiter, ← hord, pow_orderOf_eq_one]
    rfl
  have hmod := Equiv.Perm.card_fixedPoints_modEq (f := g) (p := p) (n := 1) hg
  have hcardS : Fintype.card {x : V // G.Adj f x} = (G.neighborFinset f).card := by
    rw [Fintype.card_subtype]
    rfl
  let e : Function.fixedPoints g ≃ {a : V // a ∈ fixedNeighbors σ f} :=
    { toFun := fun x => ⟨x.1.1, by
        simp only [fixedNeighbors, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨x.1.2, congrArg Subtype.val x.2⟩⟩
      invFun := fun a => ⟨⟨a.1, by
        have h := a.2
        simp only [fixedNeighbors, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at h
        exact h.1⟩, by
        have h := a.2
        simp only [fixedNeighbors, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at h
        exact Subtype.ext h.2⟩
      left_inv := fun x => rfl
      right_inv := fun a => rfl }
  have hcardF : Fintype.card (Function.fixedPoints g) = (fixedNeighbors σ f).card := by
    rw [Fintype.card_congr e, Fintype.card_coe]
  rw [hcardS, hcardF] at hmod
  exact hmod

theorem card_fixedNeighbors_of_nine_fixed {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (σ : SimpleGraph.Aut G)
    (hord : orderOf σ = p) (h9 : (fixedFinset σ).card = 9) {f : V} (hf : σ f = f) :
    (fixedNeighbors σ f).card = 4 := by
  obtain ⟨hlam1, _, _⟩ := fixed_subgraph_conway99 hG σ
  obtain ⟨hmu2, _, _⟩ := fixed_card_of_odd_prime_aut hG hp hp3 σ hord
  have hne : Nonempty {v : V // σ v = v} := ⟨⟨f, hf⟩⟩
  obtain ⟨k, hk⟩ :=
    isStronglyRegular_of_commonNeighbors_const_ge_two (fixedSubgraph σ) (by omega) hlam1 hmu2
  rw [card_fixedSubgraph_eq, h9] at hk
  obtain ⟨hsq, _, hlt⟩ := two_mul_card_pred_eq_degree_sq hk (by omega)
  have hk4 : k = 4 := by
    interval_cases k <;> omega
  have hdeg := hk.degree_eq ⟨f, hf⟩
  rw [fixedSubgraph_degree_eq, hk4] at hdeg
  exact hdeg

theorem fixed_card_of_order_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hord : orderOf σ = 3) :
    (fixedFinset σ).card ∈ ({0, 3} : Finset ℕ) := by
  have hmem := (fixed_card_exact_of_prime_order hG σ).2.2.2 hord
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
  rcases hmem with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    have hpos : 0 < (fixedFinset σ).card := by omega
    obtain ⟨f, hfmem⟩ := Finset.card_pos.mp hpos
    have hf : σ f = f := (Finset.mem_filter.mp hfmem).2
    have hdeg := card_fixedNeighbors_of_nine_fixed hG (by decide : Nat.Prime 3) (by omega) σ
      hord h hf
    have hmod := card_fixedNeighbors_modEq (by decide : Nat.Prime 3) σ hord hf
    have hN : (G.neighborFinset f).card = 14 := hG.degree_eq f
    rw [hN, hdeg] at hmod
    exact absurd hmod (by decide)

end FixedNeighbors

end Conway99
