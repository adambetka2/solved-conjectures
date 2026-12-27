module

public import Conway99.OrbitChart
public import Conway99.FixedPoints

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section SevenSets

def fourSet7 (s t : ZMod 7) : Finset (ZMod 7) := {s, -s, t, -t}

set_option maxRecDepth 1000000 in
theorem no_fourSet7 (s t : ZMod 7) : s ≠ 0 → t ≠ 0 → t ≠ s → t ≠ -s →
    (∀ j ∈ fourSet7 s t, ((fourSet7 s t).filter fun x => x - j ∈ fourSet7 s t).card ≤ 1) →
    False := by
  revert s t
  decide +kernel

set_option maxRecDepth 1000000 in
theorem card_fourSet7 (s t : ZMod 7) : s ≠ 0 → t ≠ 0 → t ≠ s → t ≠ -s →
    (fourSet7 s t).card = 4 := by
  revert s t
  decide +kernel

theorem neg_ne_self7 : ∀ t : ZMod 7, t ≠ 0 → -t ≠ t := by decide

theorem even_card_of_neg_closed7 (T : Finset (ZMod 7)) (hneg : ∀ t ∈ T, -t ∈ T)
    (h0 : (0 : ZMod 7) ∉ T) : Even T.card := by
  have hsum : ∑ t ∈ T, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun t _ => -t) ?_ ?_ ?_ ?_
    · intro t _
      decide
    · intro t ht _ h
      exact neg_ne_self7 t (fun h' => h0 (h' ▸ ht)) h
    · intro t ht
      exact hneg t ht
    · intro t _
      exact neg_neg t
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  exact (ZMod.natCast_eq_zero_iff_even).mp hsum

theorem no_symmetric_four_set7 (S : Finset (ZMod 7)) (h0 : (0 : ZMod 7) ∉ S)
    (hneg : ∀ t ∈ S, -t ∈ S) (hcard : S.card = 4)
    (h1 : ∀ j ∈ S, (S.filter fun x => x - j ∈ S).card ≤ 1) : False := by
  obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  have hs0 : s ≠ 0 := fun h => h0 (h ▸ hs)
  have hs' := hneg s hs
  have hS2 : ((S.erase s).erase (-s)).card = 2 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem hs, hcard]
    exact Finset.mem_erase.mpr ⟨neg_ne_self7 s hs0, hs'⟩
  obtain ⟨t, ht⟩ : ((S.erase s).erase (-s)).Nonempty := Finset.card_pos.mp (by omega)
  rw [Finset.mem_erase, Finset.mem_erase] at ht
  obtain ⟨hts', hts, htS⟩ := ht
  have ht0 : t ≠ 0 := fun h => h0 (h ▸ htS)
  have ht' := hneg t htS
  have hsub : fourSet7 s t ⊆ S := by
    intro x hx
    simp only [fourSet7, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hEq : fourSet7 s t = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_fourSet7 s t hs0 ht0 hts hts'])
  subst hEq
  exact no_fourSet7 s t hs0 ht0 hts hts' h1

theorem sum_split_two {M : Type*} [AddCommMonoid M] (nb : Fin 14 → Prop) [DecidablePred nb]
    (a₁ a₂ : Fin 14) (hne : a₁ ≠ a₂) (hset : univ.filter nb = {a₁, a₂})
    (e : Fin 12 ≃ {b : Fin 14 // ¬ nb b}) (f : Fin 14 → M) :
    ∑ b, f b = f a₁ + f a₂ + ∑ i, f (e i) := by
  rw [← Finset.sum_filter_add_sum_filter_not univ nb f, hset, Finset.sum_pair hne]
  congr 1
  rw [Finset.sum_subtype (p := fun b => ¬ nb b) (univ.filter fun b => ¬ nb b)
    (fun x => by simp) f]
  exact (Equiv.sum_comp e (fun x => f x.1)).symm

end SevenSets

section SevenOrbits

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem fixed_of_pow_seven (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hσ : orderOf σ = 7)
    (u : V) (hu : σ u = u) (j : ℕ) (hj0 : 0 < j) (hj : j < 7) (v : V) (hv : (σ ^ j) v = v) :
    v = u := by
  have hord : orderOf (σ ^ j) = 7 := by
    rw [orderOf_pow' σ hj0.ne', hσ]
    interval_cases j <;> decide
  have hcard := (fixed_card_exact_of_prime_order hG (σ ^ j)).2.1 hord
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  have hum : u ∈ fixedFinset (σ ^ j) := fixedFinset_subset_pow σ j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
  have hvm : v ∈ fixedFinset (σ ^ j) := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
  rw [hw, Finset.mem_singleton] at hum hvm
  rw [hvm, hum]

theorem exists_chart_seven (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hσ : orderOf σ = 7) :
    ∃ (u : V) (C : OrbitChart G 14 7), C.ρ = σ ∧ σ u = u ∧ fixedFinset σ = {u} := by
  have hcard := (fixed_card_exact_of_prime_order hG σ).2.1 hσ
  obtain ⟨u, hfix⟩ := Finset.card_eq_one.mp hcard
  have hu : σ u = u := by
    have hm : u ∈ fixedFinset σ := by rw [hfix]; simp
    exact (Finset.mem_filter.mp hm).2
  have hpow : σ ^ 7 = 1 := by
    rw [← hσ]
    exact pow_orderOf_eq_one σ
  obtain ⟨n, C, hC⟩ := exists_orbitChart (p := 7) σ hpow (fun j hj0 hj v hv h => hv (by
    have := fixed_of_pow_seven hG σ hσ u hu j hj0 hj v h
    rw [this]
    exact hu))
  have hcount := C.sum_eq (fun _ => 1)
  rw [hC, hfix] at hcount
  simp only [Finset.sum_const, Finset.card_univ, Finset.card_singleton, smul_eq_mul, mul_one,
    Fintype.card_prod, Fintype.card_fin, ZMod.card, hG.card_eq] at hcount
  have hn : n = 14 := by omega
  subst hn
  exact ⟨u, C, hC, hu, hfix⟩

theorem OrbitChart.fixNb_of_singleton {n p : ℕ} [NeZero p] (C : OrbitChart G n p) (u : V)
    (hfix : fixedFinset C.ρ = {u}) (a : Fin n) :
    C.fixNb a = if G.Adj (C.Ψ (a, 0)) u then 1 else 0 := by
  unfold OrbitChart.fixNb
  rw [hfix, Finset.filter_singleton]
  split_ifs <;> simp

theorem OrbitChart.fixCommon_of_singleton {n p : ℕ} [NeZero p] (C : OrbitChart G n p) (u : V)
    (hfix : fixedFinset C.ρ = {u}) (a b : Fin n) :
    C.fixCommon a b = if G.Adj (C.Ψ (a, 0)) u ∧ G.Adj (C.Ψ (b, 0)) u then 1 else 0 := by
  unfold OrbitChart.fixCommon
  rw [hfix, Finset.filter_singleton]
  split_ifs <;> simp

theorem OrbitChart.sum_nbr_R {n p : ℕ} [NeZero p] (C : OrbitChart G n p) (u : V)
    (hfix : fixedFinset C.ρ = {u}) (a : Fin n) :
    ∑ b, (if G.Adj (C.Ψ (b, 0)) u then C.R a b else 0) =
      (G.commonNeighborFinset (C.Ψ (a, 0)) u).card := by
  have hu : C.ρ u = u := by
    have hm : u ∈ fixedFinset C.ρ := by rw [hfix]; simp
    exact (Finset.mem_filter.mp hm).2
  have hset : G.commonNeighborFinset (C.Ψ (a, 0)) u =
      univ.filter fun x => G.Adj (C.Ψ (a, 0)) x ∧ G.Adj u x := by
    ext x
    simp
  rw [hset, Finset.card_filter, C.sum_eq, hfix, Fintype.sum_prod_type]
  simp only [Finset.sum_singleton, G.not_adj_self, and_false, ite_false, zero_add]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : ∀ t : ZMod p, G.Adj u (C.Ψ (b, t)) ↔ G.Adj (C.Ψ (b, 0)) u := by
    intro t
    rw [G.adj_comm (C.Ψ (b, 0)) u]
    exact C.adj_fixed u hu b t 0
  by_cases hb : G.Adj (C.Ψ (b, 0)) u
  · simp only [hb, ↓reduceIte]
    unfold OrbitChart.R OrbitChart.S
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    have := (e t).mpr hb
    simp [this]
  · simp only [hb, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun t _ => ?_
    have : ¬ G.Adj u (C.Ψ (b, t)) := fun h => hb ((e t).mp h)
    simp [this]

theorem sum_nbr_seven (hG : IsConway99 G) (C : OrbitChart G 14 7) (u : V)
    (hfix : fixedFinset C.ρ = {u}) :
    ∑ a : Fin 14, (if G.Adj (C.Ψ (a, 0)) u then 1 else 0) = 2 := by
  have hu : C.ρ u = u := by
    have hm : u ∈ fixedFinset C.ρ := by rw [hfix]; simp
    exact (Finset.mem_filter.mp hm).2
  have h := hG.degree_eq u
  unfold SimpleGraph.degree SimpleGraph.neighborFinset at h
  rw [Finset.card_filter, C.sum_eq, hfix, Fintype.sum_prod_type] at h
  simp only [Finset.sum_singleton, G.not_adj_self, ite_false, zero_add] at h
  have hterm : ∀ a : Fin 14, ∑ t : ZMod 7, (if G.Adj u (C.Ψ (a, t)) then 1 else 0) =
      7 * (if G.Adj (C.Ψ (a, 0)) u then 1 else 0) := by
    intro a
    have hc : ∀ t : ZMod 7, (if G.Adj u (C.Ψ (a, t)) then 1 else 0) =
        if G.Adj (C.Ψ (a, 0)) u then 1 else 0 := by
      intro t
      have e : G.Adj u (C.Ψ (a, t)) ↔ G.Adj (C.Ψ (a, 0)) u := by
        rw [G.adj_comm (C.Ψ (a, 0)) u]
        exact C.adj_fixed u hu a t 0
      by_cases h1 : G.Adj (C.Ψ (a, 0)) u <;> simp [h1, e]
    rw [Finset.sum_congr rfl fun t _ => hc t, Finset.sum_const, Finset.card_univ, ZMod.card,
      smul_eq_mul]
  rw [Finset.sum_congr rfl fun a _ => hterm a, ← Finset.mul_sum] at h
  omega

omit [Fintype V] [DecidableEq V] in
theorem even_R_self_seven {n : ℕ} (C : OrbitChart G n 7) (a : Fin n) : Even (C.R a a) :=
  even_card_of_neg_closed7 (C.S a a) (fun t ht => (C.mem_S_neg a a t).mp ht) (C.zero_notMem_S a)

theorem diag_seven {n : ℕ} (hG : IsConway99 G) (C : OrbitChart G n 7) (a : Fin n) :
    C.R a a = 0 ∨ C.R a a = 2 := by
  have hq := C.quadratic hG a a
  simp only [↓reduceIte] at hq
  have hle : C.R a a * C.R a a ≤ ∑ c, C.R a c * C.R a c :=
    Finset.single_le_sum (f := fun c => C.R a c * C.R a c) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)
  have h5 : C.R a a ≤ 5 := by nlinarith
  have h4 : C.R a a ≠ 4 := by
    intro h4
    refine no_symmetric_four_set7 (C.S a a) (C.zero_notMem_S a)
      (fun t ht => (C.mem_S_neg a a t).mp ht) h4 ?_
    intro j hj
    have hle := C.card_filter_sub_le a j
    have hadj : G.Adj (C.Ψ (a, 0)) (C.Ψ (a, j)) := (C.mem_S a a j).mp hj
    rw [hG.card_commonNeighborFinset_adj hadj] at hle
    exact hle
  obtain ⟨k, hk⟩ := even_R_self_seven C a
  omega

theorem card_fixed_pow_seven (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hσ : orderOf σ = 7)
    (u : V) (hu : σ u = u) (j : ℕ) (hj : j < 7) :
    (fixedFinset (σ ^ j)).card = if j = 0 then 99 else 1 := by
  by_cases h0 : j = 0
  · subst h0
    have : fixedFinset (σ ^ 0) = univ := by
      ext v
      simp [fixedFinset]
    rw [this, Finset.card_univ, hG.card_eq]
    rfl
  · simp only [h0, ↓reduceIte]
    have : fixedFinset (σ ^ j) = {u} := by
      ext v
      simp only [fixedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro hv
        exact fixed_of_pow_seven hG σ hσ u hu j (Nat.pos_of_ne_zero h0) hj v hv
      · rintro rfl
        rw [SimpleGraph.Aut.pow_apply]
        exact Function.iterate_fixed hu j
    rw [this, Finset.card_singleton]

theorem trace_seven (hG : IsConway99 G) (C : OrbitChart G 14 7) (hρ : orderOf C.ρ = 7)
    (u : V) (hfix : fixedFinset C.ρ = {u}) :
    ∃ m : ℕ, 7 * ∑ a : Fin 14, C.R a a + 420 = 49 * m + 126 := by
  have hu : C.ρ u = u := by
    have hm : u ∈ fixedFinset C.ρ := by rw [hfix]; simp
    exact (Finset.mem_filter.mp hm).2
  obtain ⟨m, hm⟩ := cyclic_trace_identity hG C.ρ (n := 7) (by norm_num) C.pow_eq
  refine ⟨m, ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hm
  have hfx : ∑ j ∈ Finset.range 7, (fixedFinset (C.ρ ^ j)).card = 105 := by
    rw [Finset.sum_congr rfl fun j hj =>
      card_fixed_pow_seven hG C.ρ hρ u hu j (Finset.mem_range.mp hj)]
    decide
  have hmv : ∑ j ∈ Finset.range 7, (movedToNeighborFinset (C.ρ ^ j)).card =
      7 * ∑ a : Fin 14, C.R a a := by
    calc ∑ j ∈ Finset.range 7, (movedToNeighborFinset (C.ρ ^ j)).card
        = ∑ j ∈ Finset.range 7,
            7 * ∑ a : Fin 14, (if (j : ZMod 7) ∈ C.S a a then 1 else 0) :=
          Finset.sum_congr rfl fun j _ => C.card_moved_pow j
      _ = 7 * ∑ j ∈ Finset.range 7,
            ∑ a : Fin 14, (if (j : ZMod 7) ∈ C.S a a then 1 else 0) :=
          (Finset.mul_sum _ _ _).symm
      _ = 7 * ∑ a : Fin 14,
            ∑ j ∈ Finset.range 7, (if (j : ZMod 7) ∈ C.S a a then 1 else 0) := by
          rw [Finset.sum_comm]
      _ = 7 * ∑ a : Fin 14, C.R a a := by
          rw [Finset.sum_congr rfl fun a _ => OrbitChart.sum_range_mem (C.S a a)]
          rfl
  rw [hfx, hmv] at hm
  omega

theorem seven_orbit_matrix (hG : IsConway99 G) (σ : SimpleGraph.Aut G) (hσ : orderOf σ = 7) :
    ∃ (R : Fin 12 → Fin 12 → ℕ) (c : Fin 12 → ℤ),
      (∀ s t, R s t = R t s) ∧
      (∀ s, c s = 1 ∨ c s = -1 ∨ c s = 0) ∧
      (∑ s, c s = 0) ∧ (∑ s, c s * c s = 6) ∧
      (∀ s, ∑ t, R s t = 12) ∧
      (∀ s, ∑ t, c t * (R s t : ℤ) = 0) ∧
      (∀ s t, ∑ k, (R s k : ℤ) * (R t k : ℤ) + (R s t : ℤ) + 2 * c s * c t =
        if s = t then 24 else 12) ∧
      (∀ s, R s s = 0 ∨ R s s = 2) ∧
      (∑ s, R s s = 0 ∨ ∑ s, R s s = 14) := by
  obtain ⟨u, C, hC, hu, hfix⟩ := exists_chart_seven hG σ hσ
  subst hC
  have hfixN := C.fixNb_of_singleton u hfix
  have hfixC := C.fixCommon_of_singleton u hfix
  have hN := sum_nbr_seven hG C u hfix
  have hcard2 : (univ.filter fun a : Fin 14 => G.Adj (C.Ψ (a, 0)) u).card = 2 := by
    rw [Finset.card_filter]
    exact hN
  obtain ⟨a₁, a₂, hne, hset⟩ := Finset.card_eq_two.mp hcard2
  have hnb : ∀ a : Fin 14, G.Adj (C.Ψ (a, 0)) u ↔ a = a₁ ∨ a = a₂ := by
    intro a
    have h : a ∈ univ.filter (fun a : Fin 14 => G.Adj (C.Ψ (a, 0)) u) ↔
        a ∈ ({a₁, a₂} : Finset (Fin 14)) := by rw [hset]
    simpa using h
  have hnb1 : G.Adj (C.Ψ (a₁, 0)) u := (hnb a₁).mpr (Or.inl rfl)
  have hnb2 : G.Adj (C.Ψ (a₂, 0)) u := (hnb a₂).mpr (Or.inr rfl)
  have hcard12 : Fintype.card {b : Fin 14 // ¬ G.Adj (C.Ψ (b, 0)) u} = 12 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype, hcard2]
  let e : Fin 12 ≃ {b : Fin 14 // ¬ G.Adj (C.Ψ (b, 0)) u} :=
    (Fintype.equivFinOfCardEq hcard12).symm
  have hsplit : ∀ f : Fin 14 → ℕ, ∑ b, f b = f a₁ + f a₂ + ∑ i, f (e i) :=
    fun f => sum_split_two _ a₁ a₂ hne hset e f
  have hmoved : ∀ a : Fin 14, C.Ψ (a, 0) ≠ u := by
    intro a h
    exact C.moved (a, 0) (by rw [h]; exact hu)
  have hsumnb : ∀ a : Fin 14,
      C.R a a₁ + C.R a a₂ = (G.commonNeighborFinset (C.Ψ (a, 0)) u).card := by
    intro a
    have h := C.sum_nbr_R u hfix a
    rw [← Finset.sum_filter, hset, Finset.sum_pair hne] at h
    exact h
  have hR11 : C.R a₁ a₁ = 0 := by
    have h := hsumnb a₁
    rw [hG.card_commonNeighborFinset_adj hnb1] at h
    obtain ⟨k, hk⟩ := even_R_self_seven C a₁
    omega
  have hR12 : C.R a₁ a₂ = 1 := by
    have h := hsumnb a₁
    rw [hG.card_commonNeighborFinset_adj hnb1] at h
    omega
  have hR22 : C.R a₂ a₂ = 0 := by
    have h := hsumnb a₂
    rw [hG.card_commonNeighborFinset_adj hnb2] at h
    obtain ⟨k, hk⟩ := even_R_self_seven C a₂
    omega
  have hpair : ∀ i, C.R (e i) a₁ + C.R (e i) a₂ = 2 := by
    intro i
    have h := hsumnb (e i)
    rw [hG.card_commonNeighborFinset_not_adj (hmoved _) (e i).2] at h
    exact h
  have hrow : ∀ i, ∑ k, C.R (e i) (e k) = 12 := by
    intro i
    have h := C.sum_R hG (e i)
    rw [hfixN, hsplit] at h
    simp only [(e i).2, ↓reduceIte] at h
    have := hpair i
    omega
  have hrow1 : ∑ k, C.R a₁ (e k) = 12 := by
    have h := C.sum_R hG a₁
    rw [hfixN, hsplit] at h
    simp only [hnb1, ↓reduceIte] at h
    omega
  have hsq1 : ∑ k, C.R a₁ (e k) * C.R a₁ (e k) = 18 := by
    have h := C.quadratic hG a₁ a₁
    rw [hfixC, hsplit] at h
    simp only [hnb1, and_self, ↓reduceIte, hR11, hR12] at h
    omega
  have hdot1 : ∀ i, ∑ k, C.R a₁ (e k) * C.R (e i) (e k) = 12 := by
    intro i
    have h := C.quadratic hG a₁ (e i)
    have hne1 : a₁ ≠ (e i : Fin 14) := fun h' => (e i).2 (h' ▸ hnb1)
    rw [hfixC, hsplit] at h
    simp only [(e i).2, and_false, ↓reduceIte, hne1, hR11, hR12] at h
    have h1 := hpair i
    have h2 : C.R a₁ (e i) = C.R (e i) a₁ := C.R_comm _ _
    omega
  have hquad : ∀ i j, C.R (e i) a₁ * C.R (e j) a₁ + C.R (e i) a₂ * C.R (e j) a₂ +
      ∑ k, C.R (e i) (e k) * C.R (e j) (e k) + C.R (e i) (e j) =
      14 + if i = j then 12 else 0 := by
    intro i j
    have h := C.quadratic hG (e i) (e j)
    rw [hfixC, hsplit] at h
    simp only [(e i).2, false_and, ↓reduceIte, mul_zero, add_zero] at h
    by_cases hij : i = j
    · subst hij
      simpa using h
    · have hne' : (e i : Fin 14) ≠ (e j : Fin 14) := fun h' => hij (e.injective (Subtype.ext h'))
      simpa [hij, hne'] using h
  have htr := trace_seven hG C hσ u hfix
  refine ⟨fun i j => C.R (e i) (e j), fun i => (C.R (e i) a₁ : ℤ) - 1, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro s t
    exact C.R_comm _ _
  · intro s
    have h := hpair s
    have h3 : C.R (e s) a₁ = 0 ∨ C.R (e s) a₁ = 1 ∨ C.R (e s) a₁ = 2 := by omega
    rcases h3 with h3 | h3 | h3 <;> simp [h3]
  · have hx1 : ∑ k, (C.R (e k) a₁ : ℤ) = 12 := by
      have h : ∑ k, C.R (e k) a₁ = 12 :=
        (Finset.sum_congr rfl fun k _ => C.R_comm _ _).trans hrow1
      exact_mod_cast h
    rw [Finset.sum_sub_distrib, hx1]
    simp
  · have hx1 : ∑ k, (C.R (e k) a₁ : ℤ) = 12 := by
      have h : ∑ k, C.R (e k) a₁ = 12 :=
        (Finset.sum_congr rfl fun k _ => C.R_comm _ _).trans hrow1
      exact_mod_cast h
    have hx2 : ∑ k, (C.R (e k) a₁ : ℤ) * (C.R (e k) a₁ : ℤ) = 18 := by
      have h : ∑ k, C.R (e k) a₁ * C.R (e k) a₁ = 18 :=
        (Finset.sum_congr rfl fun k _ => by rw [C.R_comm (e k) a₁]).trans hsq1
      exact_mod_cast h
    have hterm : ∀ k : Fin 12, ((C.R (e k) a₁ : ℤ) - 1) * ((C.R (e k) a₁ : ℤ) - 1) =
        (C.R (e k) a₁ : ℤ) * (C.R (e k) a₁ : ℤ) - 2 * (C.R (e k) a₁ : ℤ) + 1 := fun k => by ring
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hx1, hx2]
    simp
  · exact hrow
  · intro s
    have h1 : ∑ t, (C.R (e t) a₁ : ℤ) * (C.R (e s) (e t) : ℤ) = 12 := by
      have h : ∑ t, C.R (e t) a₁ * C.R (e s) (e t) = 12 :=
        (Finset.sum_congr rfl fun k _ => by rw [C.R_comm (e k) a₁]).trans (hdot1 s)
      exact_mod_cast h
    have h2 : ∑ t, (C.R (e s) (e t) : ℤ) = 12 := by exact_mod_cast hrow s
    have hterm : ∀ t : Fin 12, ((C.R (e t) a₁ : ℤ) - 1) * (C.R (e s) (e t) : ℤ) =
        (C.R (e t) a₁ : ℤ) * (C.R (e s) (e t) : ℤ) - (C.R (e s) (e t) : ℤ) := fun t => by ring
    rw [Finset.sum_congr rfl fun t _ => hterm t, Finset.sum_sub_distrib, h1, h2]
    norm_num
  · intro s t
    have h := hquad s t
    have hs := hpair s
    have ht := hpair t
    have hz : ((C.R (e s) a₁ : ℤ)) * (C.R (e t) a₁ : ℤ) + (C.R (e s) a₂ : ℤ) * (C.R (e t) a₂ : ℤ) +
        ∑ k, (C.R (e s) (e k) : ℤ) * (C.R (e t) (e k) : ℤ) + (C.R (e s) (e t) : ℤ) =
        14 + if s = t then 12 else 0 := by exact_mod_cast h
    have hs' : (C.R (e s) a₂ : ℤ) = 2 - (C.R (e s) a₁ : ℤ) := by
      have : (C.R (e s) a₁ : ℤ) + (C.R (e s) a₂ : ℤ) = 2 := by exact_mod_cast hs
      linarith
    have ht' : (C.R (e t) a₂ : ℤ) = 2 - (C.R (e t) a₁ : ℤ) := by
      have : (C.R (e t) a₁ : ℤ) + (C.R (e t) a₂ : ℤ) = 2 := by exact_mod_cast ht
      linarith
    rw [hs', ht'] at hz
    by_cases hst : s = t
    · simp only [hst, ↓reduceIte] at hz ⊢
      linarith
    · simp only [hst, ↓reduceIte] at hz ⊢
      linarith
  · intro s
    exact diag_seven hG C (e s)
  · obtain ⟨m, hm⟩ := htr
    rw [hsplit, hR11, hR22] at hm
    have hle : ∑ i, C.R (e i) (e i) ≤ 24 := by
      have h := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin 12))
        (fun i => C.R (e i) (e i)) 2 (fun i _ => by
          rcases diag_seven hG C (e i) with h | h <;> omega)
      simpa using h
    have heven : Even (∑ i, C.R (e i) (e i)) :=
      Finset.even_sum _ fun i _ => even_R_self_seven C (e i)
    obtain ⟨k, hk⟩ := heven
    change ∑ i, C.R (e i) (e i) = 0 ∨ ∑ i, C.R (e i) (e i) = 14
    clear * - hm hle hk
    omega

end SevenOrbits

end Conway99
