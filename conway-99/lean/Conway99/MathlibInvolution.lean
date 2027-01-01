module

public import Conway99.FlipSolution
public import Conway99.MathlibAutomorphisms

@[expose] public section
set_option autoImplicit false

namespace Conway99

section MathlibInvolution

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem card_graphAut_eq_one_or_exists_flipSolution (K : _root_.SimpleGraph V)
    [DecidableRel K.Adj] (h : K.IsSRGWith 99 14 1 2) :
    Nat.card (K ≃g K) = 1 ∨
      ∃ H : Pr → Pr → Bool, HangingSolution H ∧ FlipInvariant H := by
  rw [← Nat.card_congr (autMulEquiv K).toEquiv]
  exact card_aut_eq_one_or_exists_flipSolution (isConway99_ofMathlib K h)

theorem card_graphAut_eq_one_or_exists_signedData (K : _root_.SimpleGraph V)
    [DecidableRel K.Adj] (h : K.IsSRGWith 99 14 1 2) :
    Nat.card (K ≃g K) = 1 ∨ ∃ S : Fin 49 → Fin 49 → ℤ, SignedData S := by
  rw [← Nat.card_congr (autMulEquiv K).toEquiv]
  exact card_aut_eq_one_or_exists_signedData (isConway99_ofMathlib K h)

end MathlibInvolution

end Conway99
