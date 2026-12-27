module

public import Conway99.CyclicTrace
public import Conway99.FixedNeighbors
public import Conway99.GridPartition

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section OrderFive

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma aut_pow_two_fixed {G : SimpleGraph V} (σ : SimpleGraph.Aut G) {c : V}
    (h : σ (σ c) = c) (k : ℕ) : (σ ^ (2 * k)) c = c := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hstep, pow_add, SimpleGraph.Aut.mul_apply, pow_two, SimpleGraph.Aut.mul_apply, h, ih]

theorem fixed_of_common_fixed {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G)
    {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (σ : SimpleGraph.Aut G) (hord : orderOf σ = p)
    {f f' c : V} (hf : σ f = f) (hf' : σ f' = f') (hne : f ≠ f') (hfc : G.Adj f c)
    (hf'c : G.Adj f' c) : σ c = c := by
  have hcm : c ∈ G.commonNeighborFinset f f' :=
    (SimpleGraph.mem_commonNeighborFinset G).mpr ⟨hfc, hf'c⟩
  have hmap : ∀ x ∈ G.commonNeighborFinset f f', σ x ∈ G.commonNeighborFinset f f' := by
    intro x hx
    rw [SimpleGraph.mem_commonNeighborFinset] at hx ⊢
    exact ⟨(adj_fixed_iff σ hf x).mpr hx.1, (adj_fixed_iff σ hf' x).mpr hx.2⟩
  by_cases hadj : G.Adj f f'
  · obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hG.card_commonNeighborFinset_adj hadj)
    have h1 := hmap c hcm
    rw [hz, Finset.mem_singleton] at h1 hcm
    rw [h1, hcm]
  · obtain ⟨a, b, hab, hpair⟩ :=
      Finset.card_eq_two.mp (hG.card_commonNeighborFinset_not_adj hne hadj)
    by_contra hσc
    have h1 := hmap c hcm
    have h2 := hmap (σ c) h1
    have hinj : σ (σ c) ≠ σ c := fun h => hσc (σ.injective h)
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hcm h1 h2
    have hsq : σ (σ c) = c := by
      rcases hcm with rfl | rfl <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      all_goals first
        | exact h2
        | exact (hσc h1).elim
        | exact (hinj (h2.trans h1.symm)).elim
    have hodd : p % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd hp with h | h
      · omega
      · exact h
    have hk : p + 1 = 2 * ((p + 1) / 2) := by omega
    have hfix := aut_pow_two_fixed σ hsq ((p + 1) / 2)
    rw [← hk, pow_succ', SimpleGraph.Aut.mul_apply] at hfix
    have hpow : σ ^ p = 1 := by rw [← hord]; exact pow_orderOf_eq_one σ
    rw [hpow, SimpleGraph.Aut.one_apply] at hfix
    exact hσc hfix

theorem exists_fixed_neighbor_of_nine_fixed {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (σ : SimpleGraph.Aut G)
    (hord : orderOf σ = p) (h9 : (fixedFinset σ).card = 9) {v : V} (hv : σ v ≠ v) :
    ∃ r : V, σ r = r ∧ G.Adj r v := by
  have hfilt : ∀ r : V, (fixedFinset σ).filter (G.Adj r) = fixedNeighbors σ r := by
    intro r
    ext x
    simp only [fixedFinset, fixedNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    exact and_comm
  have hvS : v ∉ fixedFinset σ := by
    simp only [fixedFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hv
  have hone := card_filter_adj_eq_one_of_nine hG (fixedFinset σ) h9
    (fun r hr => by
      rw [hfilt r]
      exact card_fixedNeighbors_of_nine_fixed hG hp hp3 σ hord h9 (Finset.mem_filter.mp hr).2)
    (fun y hy => by
      have hyfix : σ y ≠ y := by
        simpa [fixedFinset] using hy
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      by_contra hab
      exact hyfix (fixed_of_common_fixed hG hp hp3 σ hord (Finset.mem_filter.mp ha.1).2
        (Finset.mem_filter.mp hb.1).2 hab (G.symm ha.2) (G.symm hb.2)))
    hvS
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hone
  have hrm : r ∈ (fixedFinset σ).filter (G.Adj v) := by rw [hr]; simp
  rw [Finset.mem_filter] at hrm
  exact ⟨r, (Finset.mem_filter.mp hrm.1).2, G.symm hrm.2⟩

theorem not_adj_image_of_order_five {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hord : orderOf σ = 5) (v : V) :
    ¬ G.Adj v (σ v) := by
  intro hadj
  have hv : σ v ≠ v := (G.ne_of_adj hadj).symm
  have h9 := (fixed_card_exact_of_prime_order hG σ).2.2.1 hord
  obtain ⟨r, hr, hrv⟩ :=
    exists_fixed_neighbor_of_nine_fixed hG (by decide : Nat.Prime 5) (by omega) σ hord h9 hv
  obtain ⟨_, _, hloc⟩ := conway99_local_structure hG
  obtain ⟨_, hNdeg1, _⟩ := hloc r
  have hrσ : G.Adj r (σ v) := (adj_fixed_iff σ hr v).mpr hrv
  have hrσσ : G.Adj r (σ (σ v)) := (adj_fixed_iff σ hr (σ v)).mpr hrσ
  have h1 := hNdeg1 (σ v) (G.mem_neighborFinset.mpr hrσ)
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
  have hvm : v ∈ (G.neighborFinset r).filter (G.Adj (σ v)) :=
    Finset.mem_filter.mpr ⟨G.mem_neighborFinset.mpr hrv, G.symm hadj⟩
  have hσσm : σ (σ v) ∈ (G.neighborFinset r).filter (G.Adj (σ v)) :=
    Finset.mem_filter.mpr ⟨G.mem_neighborFinset.mpr hrσσ, σ.map_rel_iff.mpr hadj⟩
  rw [hz, Finset.mem_singleton] at hvm hσσm
  have hsq : σ (σ v) = v := by rw [hσσm, hvm]
  have hpow : σ ^ 5 = 1 := by rw [← hord]; exact pow_orderOf_eq_one σ
  have h5 := congrArg (fun τ : SimpleGraph.Aut G => τ v) hpow
  simp only [pow_succ, pow_zero, one_mul, SimpleGraph.Aut.mul_apply,
    SimpleGraph.Aut.one_apply] at h5
  rw [hsq, hsq] at h5
  exact hv h5

theorem orderOf_ne_five {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G)
    (σ : SimpleGraph.Aut G) : orderOf σ ≠ 5 := by
  intro hord
  have hpow : σ ^ 5 = 1 := by rw [← hord]; exact pow_orderOf_eq_one σ
  obtain ⟨m, hm⟩ := cyclic_trace_identity hG σ (by norm_num : 0 < 5) hpow
  have hterm : ∀ j : ℕ, Nat.Coprime 5 j →
      (movedToNeighborFinset (σ ^ j)).card + 4 * (fixedFinset (σ ^ j)).card = 36 := by
    intro j hj
    have hordj : orderOf (σ ^ j) = 5 := by
      rw [Nat.Coprime.orderOf_pow (by rw [hord]; exact hj), hord]
    have h9 := (fixed_card_exact_of_prime_order hG (σ ^ j)).2.2.1 hordj
    have h0 : (movedToNeighborFinset (σ ^ j)).card = 0 := by
      rw [Finset.card_eq_zero]
      unfold movedToNeighborFinset
      rw [Finset.filter_eq_empty_iff]
      intro v _
      exact not_adj_image_of_order_five hG (σ ^ j) hordj v
    rw [h0, h9]
  have hzero : (movedToNeighborFinset (σ ^ 0)).card + 4 * (fixedFinset (σ ^ 0)).card = 396 := by
    have h0 : (movedToNeighborFinset (σ ^ 0)).card = 0 := by
      rw [Finset.card_eq_zero]
      unfold movedToNeighborFinset
      rw [Finset.filter_eq_empty_iff]
      intro v _
      simp [G.not_adj_self]
    have h99 : (fixedFinset (σ ^ 0)).card = 99 := by
      rw [← hG.card_eq, ← Finset.card_univ]
      congr 1
      ext v
      simp [fixedFinset]
    rw [h0, h99]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, hzero, hterm 1 (by decide), hterm 2 (by decide), hterm 3 (by decide),
    hterm 4 (by decide)] at hm
  omega

theorem prime_dvd_card_aut_mem {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G)
    {p : ℕ} (hp : Nat.Prime p) (hdvd : p ∣ Nat.card (SimpleGraph.Aut G)) :
    p ∈ ({2, 3, 7, 11} : Finset ℕ) := by
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ, hord⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hmem := prime_order_aut_mem hG hp σ hord
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
  rcases hmem with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact (orderOf_ne_five hG σ (hord.trans h)).elim
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

end OrderFive

end Conway99
