module

public import Conway99.NoOrderThree
public import Conway99.OrderSeven

@[expose] public section
set_option autoImplicit false

namespace Conway99

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem card_aut_dvd_two (hG : IsConway99 G) : Nat.card (SimpleGraph.Aut G) ∣ 2 := by
  have h54 : Nat.card (SimpleGraph.Aut G) ∣ 2 * 3 ^ 3 := card_aut_dvd_54 hG
  have hcop : Nat.Coprime (Nat.card (SimpleGraph.Aut G)) (3 ^ 3) :=
    Nat.Coprime.pow_right 3 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
      (not_three_dvd_card_aut hG)).symm
  exact hcop.dvd_of_dvd_mul_right h54

end Conway99
