module

public import Conway99.ExteriorReading

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Module

def CommutingLimit : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∃ x : V, finrank ℚ (commutingPairs G x) ≤ 90

end Conway99.Correspondence
