module

public import Conway99.OrderEleven

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section FixedPoints

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem fixedFinset_subset_pow {G : SimpleGraph V} (g : SimpleGraph.Aut G) (k : ℕ) :
    fixedFinset g ⊆ fixedFinset (g ^ k) := by
  intro v hv
  have hv' : g v = v := (Finset.mem_filter.mp hv).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
  rw [SimpleGraph.Aut.pow_apply]
  exact Function.iterate_fixed hv' k

theorem card_fixedFinset_le_three {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G)
    (g : SimpleGraph.Aut G) (hg : g ≠ 1) : (fixedFinset g).card ≤ 3 := by
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have hord1 : orderOf g ≠ 1 := fun h => hg (orderOf_eq_one_iff.mp h)
  have hpos : 0 < orderOf g := orderOf_pos g
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hord1
  have hordp : orderOf (g ^ (orderOf g / p)) = p := orderOf_pow_orderOf_div hpos.ne' hpd
  have hsub := Finset.card_le_card (fixedFinset_subset_pow g (orderOf g / p))
  have hmem := prime_order_aut_mem hG hp (g ^ (orderOf g / p)) hordp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · have h := (involution_fixed_structure hG _ hordp).1
    omega
  · have h := fixed_card_of_order_three hG _ hordp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> omega
  · exact (orderOf_ne_five hG _ hordp).elim
  · have h := (fixed_card_exact_of_prime_order hG (g ^ (orderOf g / 7))).2.1 hordp
    omega
  · exact (orderOf_ne_eleven hG _ hordp).elim

theorem eq_one_of_fixes_neighbors {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G)
    (g : SimpleGraph.Aut G) (u : V) (hu : g u = u) (hN : ∀ a, G.Adj u a → g a = a) : g = 1 := by
  by_contra hg
  have h3 := card_fixedFinset_le_three hG g hg
  have hsub : insert u (G.neighborFinset u) ⊆ fixedFinset g := by
    intro x hx
    rw [Finset.mem_insert] at hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
    rcases hx with rfl | hx
    · exact hu
    · exact hN x (G.mem_neighborFinset.mp hx)
  have hcard : (insert u (G.neighborFinset u)).card = 15 := by
    rw [Finset.card_insert_of_notMem (G.not_mem_neighborFinset_self u)]
    have := hG.degree_eq u
    unfold SimpleGraph.degree at this
    omega
  have := Finset.card_le_card hsub
  omega

theorem eq_of_involutions_fixing {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G)
    (σ τ : SimpleGraph.Aut G) (hσ : orderOf σ = 2) (hτ : orderOf τ = 2) (u : V)
    (huσ : σ u = u) (huτ : τ u = u) : σ = τ := by
  obtain ⟨_, _, hflipσ⟩ := involution_fixed_structure hG σ hσ
  obtain ⟨_, _, hflipτ⟩ := involution_fixed_structure hG τ hτ
  have hσ2 : σ * σ = 1 := by
    have := pow_orderOf_eq_one σ
    rwa [hσ, pow_two] at this
  obtain ⟨_, _, hloc⟩ := conway99_local_structure hG
  obtain ⟨_, hNdeg1, _⟩ := hloc u
  have hagree : ∀ a : V, G.Adj u a → σ a = τ a := by
    intro a ha
    have h1 := hNdeg1 a (G.mem_neighborFinset.mpr ha)
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
    have hσm : σ a ∈ (G.neighborFinset u).filter (G.Adj a) :=
      Finset.mem_filter.mpr
        ⟨G.mem_neighborFinset.mpr ((adj_fixed_iff σ huσ a).mpr ha), hflipσ u a huσ ha⟩
    have hτm : τ a ∈ (G.neighborFinset u).filter (G.Adj a) :=
      Finset.mem_filter.mpr
        ⟨G.mem_neighborFinset.mpr ((adj_fixed_iff τ huτ a).mpr ha), hflipτ u a huτ ha⟩
    rw [hz, Finset.mem_singleton] at hσm hτm
    rw [hσm, hτm]
  have hone : σ * τ = 1 := by
    apply eq_one_of_fixes_neighbors hG (σ * τ) u
    · rw [SimpleGraph.Aut.mul_apply, huτ, huσ]
    · intro a ha
      rw [SimpleGraph.Aut.mul_apply, ← hagree a ha]
      have h := congrArg (fun π : SimpleGraph.Aut G => π a) hσ2
      simpa [SimpleGraph.Aut.mul_apply] using h
  have h1 : σ * (σ * τ) = σ := by rw [hone, mul_one]
  rw [← mul_assoc, hσ2, one_mul] at h1
  exact h1.symm

theorem not_commute_of_order_seven_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsConway99 G) (σ κ : SimpleGraph.Aut G) (hσ : orderOf σ = 7) (hκ : orderOf κ = 3)
    (hcomm : σ * κ = κ * σ) : False := by
  have hfix1 := (fixed_card_exact_of_prime_order hG σ).2.1 hσ
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hfix1
  have huσ : σ u = u := by
    have hm : u ∈ fixedFinset σ := by rw [hu]; simp
    exact (Finset.mem_filter.mp hm).2
  have huκ : κ u = u := by
    have hm : κ u ∈ fixedFinset σ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h := congrArg (fun π : SimpleGraph.Aut G => π u) hcomm
      simp only [SimpleGraph.Aut.mul_apply] at h
      rw [h, huσ]
    rw [hu, Finset.mem_singleton] at hm
    exact hm
  have hκ3 : (fixedFinset κ).card = 3 := by
    have hmem := fixed_card_of_order_three hG κ hκ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · have hm : u ∈ fixedFinset κ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huκ⟩
      rw [Finset.card_eq_zero] at h
      rw [h] at hm
      simp at hm
    · exact h
  have hmap : ∀ x ∈ fixedFinset κ, σ x ∈ fixedFinset κ := by
    intro x hx
    have hx' : κ x = x := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h := congrArg (fun π : SimpleGraph.Aut G => π x) hcomm
    simp only [SimpleGraph.Aut.mul_apply] at h
    rw [← h, hx']
  have hpowmap : ∀ (j : ℕ) (x : V), x ∈ fixedFinset κ → (σ ^ j) x ∈ fixedFinset κ := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih =>
      intro x hx
      rw [pow_succ', SimpleGraph.Aut.mul_apply]
      exact hmap _ (ih x hx)
  have hfree : ∀ j : ℕ, 0 < j → j < 7 → ∀ x, (σ ^ j) x = x → x = u := by
    intro j hj0 hj7 x hx
    have hcop : Nat.Coprime (orderOf σ) j := by
      rw [hσ]
      exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr
        (fun hd => by have := Nat.le_of_dvd hj0 hd; omega)
    have hord : orderOf (σ ^ j) = 7 := by rw [hcop.orderOf_pow, hσ]
    have h1 := (fixed_card_exact_of_prime_order hG (σ ^ j)).2.1 hord
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
    have hxm : x ∈ fixedFinset (σ ^ j) := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    have hum : u ∈ fixedFinset (σ ^ j) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
      rw [SimpleGraph.Aut.pow_apply]
      exact Function.iterate_fixed huσ j
    rw [hw, Finset.mem_singleton] at hxm hum
    rw [hxm, hum]
  have hsub : fixedFinset κ ⊆ {u} := by
    intro x hx
    rw [Finset.mem_singleton]
    by_contra hxu
    have hinj : Set.InjOn (fun j : ℕ => (σ ^ j) x) (Finset.range 7 : Set ℕ) := by
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · apply hxu
        apply hfree (j - i) (by omega) (by omega) x
        apply (σ ^ i).injective
        rw [← SimpleGraph.Aut.mul_apply, ← pow_add]
        have : i + (j - i) = j := by omega
        rw [this]
        exact hij.symm
      · apply hxu
        apply hfree (i - j) (by omega) (by omega) x
        apply (σ ^ j).injective
        rw [← SimpleGraph.Aut.mul_apply, ← pow_add]
        have : j + (i - j) = i := by omega
        rw [this]
        exact hij
    have hle := Finset.card_le_card_of_injOn (fun j : ℕ => (σ ^ j) x)
      (fun j _ => hpowmap j x hx) hinj
    rw [Finset.card_range, hκ3] at hle
    omega
  have := Finset.card_le_card hsub
  rw [hκ3, Finset.card_singleton] at this
  omega

theorem orderOf_ne_twentyone {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G)
    (ρ : SimpleGraph.Aut G) : orderOf ρ ≠ 21 := by
  intro h21
  have h7 : orderOf (ρ ^ 3) = 7 := by
    rw [orderOf_pow' ρ (by norm_num : (3 : ℕ) ≠ 0), h21]
    decide
  have h3 : orderOf (ρ ^ 7) = 3 := by
    rw [orderOf_pow' ρ (by norm_num : (7 : ℕ) ≠ 0), h21]
    decide
  refine not_commute_of_order_seven_three hG (ρ ^ 3) (ρ ^ 7) h7 h3 ?_
  rw [← pow_add, ← pow_add]

theorem not_inverts_of_order_seven {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G)
    (σ τ : SimpleGraph.Aut G) (hσ : orderOf σ = 7) (hτ : orderOf τ = 2)
    (hinv : τ * σ * τ = σ⁻¹) : False := by
  have hτ2 : τ * τ = 1 := by
    have := pow_orderOf_eq_one τ
    rwa [hτ, pow_two] at this
  have hfix1 := (fixed_card_exact_of_prime_order hG σ).2.1 hσ
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hfix1
  have huσ : σ u = u := by
    have hm : u ∈ fixedFinset σ := by rw [hu]; simp
    exact (Finset.mem_filter.mp hm).2
  have hστ : σ * τ = τ * σ⁻¹ := by
    have h1 : τ * (τ * σ * τ) = τ * σ⁻¹ := by rw [hinv]
    rw [← mul_assoc, ← mul_assoc, hτ2, one_mul] at h1
    exact h1
  have huτ : τ u = u := by
    have hm : τ u ∈ fixedFinset σ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h := congrArg (fun π : SimpleGraph.Aut G => π u) hστ
      simp only [SimpleGraph.Aut.mul_apply] at h
      rw [h]
      have hinvu : σ⁻¹ u = u := by
        rw [SimpleGraph.Aut.inv_apply]
        have := congrArg σ.symm huσ
        rw [SimpleGraph.Iso.symm_apply_apply] at this
        exact this.symm
      rw [hinvu]
    rw [hu, Finset.mem_singleton] at hm
    exact hm
  have hsq : (τ * σ) * (τ * σ) = 1 := by
    calc τ * σ * (τ * σ) = (τ * σ * τ) * σ := by simp only [mul_assoc]
      _ = σ⁻¹ * σ := by rw [hinv]
      _ = 1 := inv_mul_cancel σ
  have hne : τ * σ ≠ 1 := by
    intro h
    have h1 : σ = τ⁻¹ := eq_inv_of_mul_eq_one_right h
    have h2 : orderOf σ = orderOf τ := by rw [h1, orderOf_inv]
    rw [hσ, hτ] at h2
    omega
  have hord : orderOf (τ * σ) = 2 := orderOf_eq_prime (by rw [pow_two]; exact hsq) hne
  have heq := eq_of_involutions_fixing hG τ (τ * σ) hτ hord u huτ
    (by rw [SimpleGraph.Aut.mul_apply, huσ, huτ])
  have h1 : σ = 1 := by
    have h2 : τ * 1 = τ * σ := by rw [mul_one]; exact heq
    exact (mul_left_cancel h2).symm
  rw [h1, orderOf_one] at hσ
  omega

theorem card_stabilizer_dvd {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G)
    (v : V) : Nat.card (MulAction.stabilizer (SimpleGraph.Aut G) v) ∣ 42 := by
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have hdvd : Nat.card (MulAction.stabilizer (SimpleGraph.Aut G) v) ∣ 378 :=
    (Subgroup.card_subgroup_dvd_card _).trans (card_aut_dvd_378 hG)
  have h9 : ¬ 9 ∣ Nat.card (MulAction.stabilizer (SimpleGraph.Aut G) v) := by
    intro h9
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have h9' : 3 ^ 2 ∣ Nat.card (MulAction.stabilizer (SimpleGraph.Aut G) v) := h9
    obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime
      (G := MulAction.stabilizer (SimpleGraph.Aut G) v) 3 h9'
    have hK' : Nat.card (K.map (MulAction.stabilizer (SimpleGraph.Aut G) v).subtype) = 9 := by
      rw [Subgroup.card_map_of_injective (Subgroup.subtype_injective _), hK]
      norm_num
    obtain ⟨g, hg, hgv⟩ := exists_moved_of_card_nine hG _ hK' v
    apply hgv
    obtain ⟨y, _, rfl⟩ := Subgroup.mem_map.mp hg
    exact MulAction.mem_stabilizer_iff.mp y.2
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hpk378 := hpk.trans hdvd
  have hp378 : p ∣ 378 := dvd_trans (dvd_pow_self p hk.ne') hpk378
  have hpmem : p = 2 ∨ p = 3 ∨ p = 7 := by
    have h1 : p ∣ 2 * 3 ^ 3 * 7 := by norm_num; exact hp378
    rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
          (hp.dvd_of_dvd_pow h)))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h))
  rcases hpmem with rfl | rfl | rfl
  · have hk1 : k < 2 := by
      by_contra hk2
      have h4 : 2 ^ 2 ∣ 378 := (pow_dvd_pow 2 (not_lt.mp hk2)).trans hpk378
      norm_num at h4
    interval_cases k
    norm_num
  · have hk1 : k < 2 := by
      by_contra hk2
      exact h9 ((pow_dvd_pow 3 (not_lt.mp hk2)).trans hpk)
    interval_cases k
    norm_num
  · have hk1 : k < 2 := by
      by_contra hk2
      have h49 : 7 ^ 2 ∣ 378 := (pow_dvd_pow 7 (not_lt.mp hk2)).trans hpk378
      norm_num at h49
    interval_cases k
    norm_num

end FixedPoints

end Conway99
