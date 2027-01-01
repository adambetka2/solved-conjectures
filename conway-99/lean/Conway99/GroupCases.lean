module

public import Conway99.FixedPoints

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section GroupCases

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem divisor_378_modEq_one : ∀ n ∈ Nat.divisors 378, n % 7 = 1 → n = 1 := by decide

theorem card_sylow_seven {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G) :
    Nat.card (Sylow 7 (SimpleGraph.Aut G)) = 1 := by
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨P⟩ : Nonempty (Sylow 7 (SimpleGraph.Aut G)) := inferInstance
  have h1 : Nat.card (Sylow 7 (SimpleGraph.Aut G)) ∣ 378 :=
    ((Sylow.card_dvd_index P).trans (Subgroup.index_dvd_card _)).trans (card_aut_dvd_378 hG)
  have h2 : Nat.card (Sylow 7 (SimpleGraph.Aut G)) ≡ 1 [MOD 7] := card_sylow_modEq_one 7 _
  exact divisor_378_modEq_one _ (Nat.mem_divisors.mpr ⟨h1, by norm_num⟩) h2

theorem not_nine_dvd_of_seven_dvd {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G)
    (h7 : 7 ∣ Nat.card (SimpleGraph.Aut G)) : ¬ 9 ∣ Nat.card (SimpleGraph.Aut G) := by
  intro h9
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' 7 h7
  have h9' : 3 ^ 2 ∣ Nat.card (SimpleGraph.Aut G) := h9
  obtain ⟨Q, hQ⟩ := Sylow.exists_subgroup_card_pow_prime 3 h9'
  have hsub := (Nat.card_eq_one_iff_unique.mp (card_sylow_seven hG)).1
  obtain ⟨P⟩ : Nonempty (Sylow 7 (SimpleGraph.Aut G)) := inferInstance
  have hmemP : ∀ g : SimpleGraph.Aut G, orderOf g = 7 → g ∈ (P : Subgroup (SimpleGraph.Aut G)) := by
    intro g hg
    have hcard : Nat.card (Subgroup.zpowers g) = 7 ^ 1 := by
      rw [Nat.card_zpowers, hg, pow_one]
    obtain ⟨P', hP'⟩ := (IsPGroup.of_card hcard).exists_le_sylow
    have hPP : P' = P := Subsingleton.elim _ _
    rw [← hPP]
    exact hP' (Subgroup.mem_zpowers g)
  have hcardP : Nat.card (P : Subgroup (SimpleGraph.Aut G)) ≤ 7 := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp P.isPGroup
    have hdvd : Nat.card (P : Subgroup (SimpleGraph.Aut G)) ∣ 378 :=
      (Subgroup.card_subgroup_dvd_card _).trans (card_aut_dvd_378 hG)
    rw [hn] at hdvd ⊢
    have hn1 : n < 2 := by
      by_contra hn2
      have h49 : 7 ^ 2 ∣ 378 := (pow_dvd_pow 7 (not_lt.mp hn2)).trans hdvd
      norm_num at h49
    interval_cases n <;> norm_num
  have : Fintype Q := Fintype.ofFinite Q
  have : Fintype (P : Subgroup (SimpleGraph.Aut G)) := Fintype.ofFinite _
  let f : Q → (P : Subgroup (SimpleGraph.Aut G)) := fun κ =>
    ⟨(κ : SimpleGraph.Aut G) * σ * (κ : SimpleGraph.Aut G)⁻¹, hmemP _
      (((SemiconjBy.conj_mk (κ : SimpleGraph.Aut G) σ).orderOf_eq _).symm.trans hσ)⟩
  have hlt : Fintype.card (P : Subgroup (SimpleGraph.Aut G)) < Fintype.card Q := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hQ]
    omega
  obtain ⟨κ₁, κ₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have heq' : (κ₁ : SimpleGraph.Aut G) * σ * (κ₁ : SimpleGraph.Aut G)⁻¹ =
      (κ₂ : SimpleGraph.Aut G) * σ * (κ₂ : SimpleGraph.Aut G)⁻¹ := congrArg Subtype.val heq
  let κ : SimpleGraph.Aut G := (κ₂ : SimpleGraph.Aut G)⁻¹ * (κ₁ : SimpleGraph.Aut G)
  have hκQ : κ ∈ Q := Q.mul_mem (Q.inv_mem κ₂.2) κ₁.2
  have hκ1 : κ ≠ 1 := by
    intro h
    apply hne
    apply Subtype.ext
    have h' : (κ₂ : SimpleGraph.Aut G)⁻¹ * (κ₁ : SimpleGraph.Aut G) = 1 := h
    exact (inv_mul_eq_one.mp h').symm
  have hcomm : σ * κ = κ * σ := by
    have h1 : (κ₂ : SimpleGraph.Aut G)⁻¹ * ((κ₁ : SimpleGraph.Aut G) * σ *
        (κ₁ : SimpleGraph.Aut G)⁻¹) * (κ₁ : SimpleGraph.Aut G) =
        (κ₂ : SimpleGraph.Aut G)⁻¹ * ((κ₂ : SimpleGraph.Aut G) * σ *
        (κ₂ : SimpleGraph.Aut G)⁻¹) * (κ₁ : SimpleGraph.Aut G) := by rw [heq']
    have h2 : (κ₂ : SimpleGraph.Aut G)⁻¹ * ((κ₁ : SimpleGraph.Aut G) * σ *
        (κ₁ : SimpleGraph.Aut G)⁻¹) * (κ₁ : SimpleGraph.Aut G) = κ * σ := by
      simp only [κ, mul_assoc, inv_mul_cancel, mul_one]
    have h3 : (κ₂ : SimpleGraph.Aut G)⁻¹ * ((κ₂ : SimpleGraph.Aut G) * σ *
        (κ₂ : SimpleGraph.Aut G)⁻¹) * (κ₁ : SimpleGraph.Aut G) = σ * κ := by
      simp only [κ, mul_assoc, inv_mul_cancel_left]
    rw [h2, h3] at h1
    exact h1.symm
  have hordκ : orderOf κ ∣ 3 ^ 2 := by
    have h := orderOf_dvd_natCard (⟨κ, hκQ⟩ : Q)
    rw [hQ] at h
    rw [← Subgroup.orderOf_coe] at h
    exact h
  obtain ⟨j, hj, hjeq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hordκ
  interval_cases j
  · exact hκ1 (orderOf_eq_one_iff.mp (by simpa using hjeq))
  · exact not_commute_of_order_seven_three hG σ κ hσ (by simpa using hjeq) hcomm
  · have h9o : orderOf κ = 9 := by simpa using hjeq
    have h3o : orderOf (κ ^ 3) = 3 := by
      rw [orderOf_pow' κ (by norm_num : (3 : ℕ) ≠ 0), h9o]
      decide
    refine not_commute_of_order_seven_three hG σ (κ ^ 3) hσ h3o ?_
    have hc : Commute σ κ := hcomm
    exact (hc.pow_right 3).eq

theorem fixes_of_order_seven {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G)
    (σ τ : SimpleGraph.Aut G) (hσ : orderOf σ = 7) (u : V) (hu : σ u = u) : τ u = u := by
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hsub := (Nat.card_eq_one_iff_unique.mp (card_sylow_seven hG)).1
  have hfix1 := (fixed_card_exact_of_prime_order hG σ).2.1 hσ
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hfix1
  have hmemP : ∀ g : SimpleGraph.Aut G, orderOf g = 7 → ∃ P : Sylow 7 (SimpleGraph.Aut G),
      g ∈ (P : Subgroup (SimpleGraph.Aut G)) := by
    intro g hg
    have hcard : Nat.card (Subgroup.zpowers g) = 7 ^ 1 := by
      rw [Nat.card_zpowers, hg, pow_one]
    obtain ⟨P', hP'⟩ := (IsPGroup.of_card hcard).exists_le_sylow
    exact ⟨P', hP' (Subgroup.mem_zpowers g)⟩
  obtain ⟨P, hσP⟩ := hmemP σ hσ
  have hconj : orderOf (τ * σ * τ⁻¹) = 7 :=
    ((SemiconjBy.conj_mk τ σ).orderOf_eq _).symm.trans hσ
  obtain ⟨P', hcP'⟩ := hmemP _ hconj
  have hPP : P' = P := Subsingleton.elim _ _
  rw [hPP] at hcP'
  have hcardP : Nat.card (P : Subgroup (SimpleGraph.Aut G)) = 7 := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp P.isPGroup
    have hdvd : Nat.card (P : Subgroup (SimpleGraph.Aut G)) ∣ 378 :=
      (Subgroup.card_subgroup_dvd_card _).trans (card_aut_dvd_378 hG)
    have h7dvd : orderOf (⟨σ, hσP⟩ : (P : Subgroup (SimpleGraph.Aut G))) ∣
        Nat.card (P : Subgroup (SimpleGraph.Aut G)) := orderOf_dvd_natCard _
    rw [← Subgroup.orderOf_coe] at h7dvd
    simp only [hσ] at h7dvd
    rw [hn] at hdvd h7dvd ⊢
    have hn1 : n < 2 := by
      by_contra hn2
      have h49 : 7 ^ 2 ∣ 378 := (pow_dvd_pow 7 (not_lt.mp hn2)).trans hdvd
      norm_num at h49
    interval_cases n
    · norm_num at h7dvd
    · norm_num
  have hzp : Subgroup.zpowers σ = (P : Subgroup (SimpleGraph.Aut G)) := by
    apply Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).mpr hσP)
    rw [hcardP, Nat.card_zpowers, hσ]
  rw [← hzp] at hcP'
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hcP'
  have hσinv : σ⁻¹ u = u := by
    rw [SimpleGraph.Aut.inv_apply]
    have := congrArg σ.symm hu
    rw [SimpleGraph.Iso.symm_apply_apply] at this
    exact this.symm
  have hzfix : ∀ k : ℤ, (σ ^ k) u = u := by
    intro k
    cases k with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, SimpleGraph.Aut.pow_apply]
      exact Function.iterate_fixed hu n
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow, SimpleGraph.Aut.pow_apply]
      exact Function.iterate_fixed hσinv (n + 1)
  have hcu : (τ * σ * τ⁻¹) u = u := by rw [← hk]; exact hzfix k
  have hτinv : σ (τ⁻¹ u) = τ⁻¹ u := by
    have h := congrArg (fun x => τ⁻¹ x) hcu
    simp only [SimpleGraph.Aut.mul_apply] at h
    have h2 : τ⁻¹ (τ (σ (τ⁻¹ u))) = σ (τ⁻¹ u) := by
      rw [← SimpleGraph.Aut.mul_apply τ⁻¹ τ, inv_mul_cancel, SimpleGraph.Aut.one_apply]
    rw [h2] at h
    exact h
  have hum : u ∈ fixedFinset σ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  have hvm : τ⁻¹ u ∈ fixedFinset σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτinv⟩
  rw [hw, Finset.mem_singleton] at hum hvm
  have h3 : τ⁻¹ u = u := by rw [hvm, hum]
  have h4 : τ (τ⁻¹ u) = τ u := congrArg (fun x => τ x) h3
  rw [← SimpleGraph.Aut.mul_apply, mul_inv_cancel, SimpleGraph.Aut.one_apply] at h4
  exact h4.symm

theorem commute_of_order_seven_two {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G)
    (σ τ : SimpleGraph.Aut G) (hσ : orderOf σ = 7) (hτ : orderOf τ = 2) : σ * τ = τ * σ := by
  have hfix1 := (fixed_card_exact_of_prime_order hG σ).2.1 hσ
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hfix1
  have huσ : σ u = u := by
    have hm : u ∈ fixedFinset σ := by rw [hu]; simp
    exact (Finset.mem_filter.mp hm).2
  have huτ := fixes_of_order_seven hG σ τ hσ u huσ
  have hσinv : σ⁻¹ u = u := by
    rw [SimpleGraph.Aut.inv_apply]
    have := congrArg σ.symm huσ
    rw [SimpleGraph.Iso.symm_apply_apply] at this
    exact this.symm
  have hconj : orderOf (σ * τ * σ⁻¹) = 2 :=
    ((SemiconjBy.conj_mk σ τ).orderOf_eq _).symm.trans hτ
  have hcu : (σ * τ * σ⁻¹) u = u := by
    rw [SimpleGraph.Aut.mul_apply, SimpleGraph.Aut.mul_apply, hσinv, huτ, huσ]
  have heq := eq_of_involutions_fixing hG (σ * τ * σ⁻¹) τ hconj hτ u hcu huτ
  have h1 : σ * τ * σ⁻¹ * σ = τ * σ := by rw [heq]
  rw [mul_assoc, inv_mul_cancel, mul_one] at h1
  exact h1

theorem card_aut_dvd_54_or_42 {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsConway99 G) :
    Nat.card (SimpleGraph.Aut G) ∣ 54 ∨ Nat.card (SimpleGraph.Aut G) ∣ 42 := by
  have h := card_aut_dvd_378 hG
  by_cases h7 : 7 ∣ Nat.card (SimpleGraph.Aut G)
  · right
    have h9 := not_nine_dvd_of_seven_dvd hG h7
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have hmem := prime_dvd_card_aut_mem_three hG hp (dvd_trans (dvd_pow_self p hk.ne') hpk)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · have hk1 : k < 2 := by
        by_contra hk2
        exact not_four_dvd_card_aut hG ((pow_dvd_pow 2 (not_lt.mp hk2)).trans hpk)
      interval_cases k
      norm_num
    · have hk1 : k < 2 := by
        by_contra hk2
        exact h9 ((pow_dvd_pow 3 (not_lt.mp hk2)).trans hpk)
      interval_cases k
      norm_num
    · have hk1 : k < 2 := by
        by_contra hk2
        exact not_49_dvd_card_aut hG ((pow_dvd_pow 7 (not_lt.mp hk2)).trans hpk)
      interval_cases k
      norm_num
  · left
    have hcop : Nat.Coprime (Nat.card (SimpleGraph.Aut G)) 7 :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h7)
    have h' : Nat.card (SimpleGraph.Aut G) ∣ 54 * 7 := by
      norm_num
      exact h
    exact hcop.dvd_of_dvd_mul_right h'

end GroupCases

end Conway99
