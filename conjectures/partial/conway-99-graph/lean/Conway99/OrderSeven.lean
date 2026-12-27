module

public import Conway99.SevenGram
public import Conway99.SevenSearch.Pattern331
public import Conway99.SevenSearch.Pattern223
public import Conway99.OrderFourteen

@[expose] public section
set_option autoImplicit false

namespace Conway99

theorem seven_search (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 3) (hpos : 1 ≤ a + b) :
    GramSearch.dfs (SevenGram.spec2 a b (7 - a - b)) 12 0 GramSearch.init = false := by
  have hcases : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 1) ∨
      (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
      (a = 3 ∧ b = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact SevenGram.Pattern016.search
  · exact SevenGram.Pattern025.search
  · exact SevenGram.Pattern034.search
  · exact SevenGram.Pattern115.search
  · exact SevenGram.Pattern124.search
  · exact SevenGram.Pattern133.search
  · exact SevenGram.Pattern223.search
  · exact SevenGram.Pattern232.search
  · exact SevenGram.Pattern331.search

section OrderSeven

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem orderOf_ne_seven (hG : IsConway99 G) (σ : SimpleGraph.Aut G) : orderOf σ ≠ 7 := by
  intro hσ
  obtain ⟨R, c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := seven_orbit_matrix hG σ hσ
  have hd : SevenGram.OrbitData R c := ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  rcases h9 with h0 | h14
  · exact SevenGram.trace0_false SevenGram.Traceless.search hd h0
  · exact SevenGram.trace14_false seven_search hd h14

theorem not_seven_dvd_card_aut (hG : IsConway99 G) : ¬ 7 ∣ Nat.card (SimpleGraph.Aut G) := by
  intro h
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' 7 h
  exact orderOf_ne_seven hG σ hσ

theorem card_aut_dvd_54 (hG : IsConway99 G) : Nat.card (SimpleGraph.Aut G) ∣ 54 := by
  rcases card_aut_dvd_54_or_21 hG with h | h
  · exact h
  · have hcop : Nat.Coprime (Nat.card (SimpleGraph.Aut G)) 7 :=
      Nat.coprime_comm.mp
        ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (not_seven_dvd_card_aut hG))
    have h' : Nat.card (SimpleGraph.Aut G) ∣ 3 * 7 := by
      norm_num
      exact h
    exact (hcop.dvd_of_dvd_mul_right h').trans (by norm_num)

end OrderSeven

end Conway99
