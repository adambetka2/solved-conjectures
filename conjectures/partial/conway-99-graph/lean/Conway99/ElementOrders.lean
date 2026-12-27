module

public import Conway99.OrderSeven
public import Conway99.OrderNine

@[expose] public section
set_option autoImplicit false

namespace Conway99

section ElementOrders

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem orderOf_mem (hG : IsConway99 G) (σ : SimpleGraph.Aut G) :
    orderOf σ ∈ ({1, 2, 3, 6} : Finset ℕ) := by
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have hdvd : orderOf σ ∣ 54 := (orderOf_dvd_natCard σ).trans (card_aut_dvd_54 hG)
  have h9 : ¬ 9 ∣ orderOf σ := by
    rintro ⟨k, hk⟩
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hk
      rw [hk] at hdvd
      omega
    have hord : orderOf (σ ^ k) = 9 := by
      rw [orderOf_pow_of_dvd hk0 ⟨9, by rw [hk, mul_comm]⟩, hk]
      exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0)
    exact orderOf_ne_nine hG _ hord
  obtain ⟨d, hd⟩ : ∃ d, orderOf σ = d := ⟨_, rfl⟩
  rw [hd] at hdvd h9 ⊢
  have hle : d ≤ 54 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases d <;> first | decide | exact absurd hdvd (by decide) | exact absurd (by decide) h9

theorem pow_six_eq_one (hG : IsConway99 G) (σ : SimpleGraph.Aut G) : σ ^ 6 = 1 := by
  have h := orderOf_mem hG σ
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  refine orderOf_dvd_iff_pow_eq_one.mp ?_
  rcases h with h | h | h | h <;> rw [h] <;> decide

theorem card_stabilizer_dvd_six (hG : IsConway99 G) (v : V) :
    Nat.card (MulAction.stabilizer (SimpleGraph.Aut G) v) ∣ 6 := by
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have h42 := card_stabilizer_dvd hG v
  have h54 : Nat.card (MulAction.stabilizer (SimpleGraph.Aut G) v) ∣ 54 :=
    (Subgroup.card_subgroup_dvd_card _).trans (card_aut_dvd_54 hG)
  have h := Nat.dvd_gcd h42 h54
  rwa [show Nat.gcd 42 54 = 6 by decide] at h

end ElementOrders

end Conway99
