module

public import Conway99.GroupTwo
public import Conway99.MathlibAutomorphisms

@[expose] public section
set_option autoImplicit false

namespace Conway99

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem card_graphAut_dvd_two (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) : Nat.card (H ≃g H) ∣ 2 := by
  rw [← Nat.card_congr (autMulEquiv H).toEquiv]
  exact card_aut_dvd_two (isConway99_ofMathlib H h)

theorem orderOf_graphAut_ne_three (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (σ : H ≃g H) : orderOf σ ≠ 3 := by
  rw [← (autMulEquiv H).symm.orderOf_eq σ]
  exact orderOf_ne_three (isConway99_ofMathlib H h) _

end Conway99
