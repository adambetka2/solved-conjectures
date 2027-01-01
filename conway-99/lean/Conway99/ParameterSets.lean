module

public import Conway99.SrgSpectral

@[expose] public section
set_option autoImplicit false

namespace Conway99

open Finset

section ParameterSets

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem two_mul_card_pred_eq_degree_sq {G : SimpleGraph V} [DecidableRel G.Adj] {v k : ℕ}
    (hG : IsStronglyRegular G v k 1 2) (hv : 0 < v) :
    2 * (v - 1) = k * k ∧ Even k ∧ k < v := by
  have hcard : 0 < Fintype.card V := by rw [hG.card_eq]; exact hv
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hcard
  have hlam : ∀ u w : V, G.Adj u w → (G.commonNeighborFinset u w).card = 1 :=
    fun u w h => hG.card_commonNeighborFinset_adj h
  have hkeven : Even k := by
    rw [← hG.degree_eq u]
    exact even_degree_of_common_adj_one G hlam u
  have hk_lt : k < v := by
    have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
      intro x hx
      exact Finset.mem_erase.mpr
        ⟨(G.ne_of_adj (G.mem_neighborFinset.mp hx)).symm, Finset.mem_univ x⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hG.card_eq] at hle
    have hdeg := hG.degree_eq u
    unfold SimpleGraph.degree at hdeg
    omega
  have hparam := srg_param_eq hG hv
  refine ⟨?_, hkeven, hk_lt⟩
  obtain ⟨t, ht⟩ := hkeven
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · subst ht0
    simp only [add_zero] at ht
    subst ht
    simp at hparam
    omega
  · obtain ⟨m, hm⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    obtain ⟨n, hn⟩ : ∃ n, v = k + 1 + n := ⟨v - k - 1, by omega⟩
    subst hm
    subst hn
    have h1 : m + 2 - 1 - 1 = m := by omega
    have h2 : m + 2 + 1 + n - (m + 2) - 1 = n := by omega
    have h3 : m + 2 + 1 + n - 1 = m + 2 + n := by omega
    rw [h1, h2] at hparam
    rw [h3]
    have h4 : (m + 2) * (m + 2) = (m + 2) * m + 2 * m + 4 := by ring
    linarith

theorem degree_mem_of_srg_lam1_mu2 {G : SimpleGraph V} [DecidableRel G.Adj] {v k : ℕ}
    (hG : IsStronglyRegular G v k 1 2) (hv : 0 < v) :
    k ∈ ({0, 2, 4, 14, 22, 112, 994} : Finset ℕ) := by
  obtain ⟨hsq, hkeven, hk_lt⟩ := two_mul_card_pred_eq_degree_sq hG hv
  by_contra hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  obtain ⟨hk0, hk2, hk4, hk14, hk22, hk112, hk994⟩ := hk
  obtain ⟨t, ht⟩ := hkeven
  have hk6 : 6 ≤ k := by omega
  have hsqz : 2 * ((v : ℤ) - 1) = (k : ℤ) * k := by
    have h := hsq
    zify [show 1 ≤ v from hv] at h
    exact h
  have hkz : (6 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk6
  have hkv : k + 1 < v := by
    have h : (k : ℤ) + 1 < (v : ℤ) := by nlinarith
    exact_mod_cast h
  refine srg_impossible_of_spectral_obstruction hG (by omega) hkv ?_ ?_
  · rintro ⟨_, h0⟩
    push_cast at h0
    have h4 : (k : ℤ) * ((k : ℤ) - 4) = 0 := by nlinarith
    rcases mul_eq_zero.mp h4 with h | h
    · omega
    · omega
  · intro d f g hd hdsq hfg hdiv
    have habs : (((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)).natAbs = 1 := by decide
    have hdsq' : d * d = 4 * k - 7 := by
      rw [hdsq, habs]
      omega
    have hDsq : (d : ℤ) * d = 4 * (k : ℤ) - 7 := by
      have h := hdsq'
      zify [show 7 ≤ 4 * k by omega] at h
      exact h
    have hdiv' : (d : ℤ) * ((f : ℤ) - g) = (v : ℤ) - 1 - 2 * k := by
      push_cast at hdiv
      linarith
    have h63 : (63 : ℤ) = (d : ℤ) * ((d : ℤ) ^ 3 - 2 * d - 32 * ((f : ℤ) - g)) := by
      linear_combination (16 : ℤ) * hsqz + 32 * hdiv' + (9 - (d : ℤ) ^ 2 - 4 * k) * hDsq
    have hdvd : (d : ℤ) ∣ 63 := ⟨_, h63⟩
    have hd63 : d ∣ 63 := by exact_mod_cast hdvd
    have hdle : d ≤ 63 := Nat.le_of_dvd (by norm_num) hd63
    interval_cases d <;> omega

theorem card_degree_mem_of_srg_lam1_mu2 {G : SimpleGraph V} [DecidableRel G.Adj] {v k : ℕ}
    (hG : IsStronglyRegular G v k 1 2) (hv : 0 < v) :
    (v, k) ∈ ({(1, 0), (3, 2), (9, 4), (99, 14), (243, 22), (6273, 112), (494019, 994)} :
      Finset (ℕ × ℕ)) := by
  obtain ⟨hsq, _, _⟩ := two_mul_card_pred_eq_degree_sq hG hv
  have hk := degree_mem_of_srg_lam1_mu2 hG hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end ParameterSets

end Conway99
