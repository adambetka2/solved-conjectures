module

public import Conway99.FreePlane
public import Conway99.SylowThree

@[expose] public section
set_option autoImplicit false

namespace Conway99

section GroupEighteen

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem not_27_dvd_card_aut (hG : IsConway99 G) : ¬ 27 ∣ Nat.card (SimpleGraph.Aut G) := by
  intro h
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨P, hP⟩ := Sylow.exists_subgroup_card_pow_prime 3 (n := 3) (by simpa using h)
  exact subgroup_27_false hG (fun α β hα hβ hc => exists_fixed_plane hG α β hα hβ hc) P
    (by rw [hP]; norm_num)

theorem divisor_54_dvd_18 : ∀ n ∈ Nat.divisors 54, ¬ 27 ∣ n → n ∣ 18 := by decide

theorem card_aut_dvd_18 (hG : IsConway99 G) : Nat.card (SimpleGraph.Aut G) ∣ 18 :=
  divisor_54_dvd_18 _ (Nat.mem_divisors.mpr ⟨card_aut_dvd_54 hG, by norm_num⟩)
    (not_27_dvd_card_aut hG)

end GroupEighteen

end Conway99
