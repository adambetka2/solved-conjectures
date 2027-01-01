module

public import Conway99.SquareBoundary

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

def HundredBalanced : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → 100 ≤ Module.finrank ℚ (balancedSpace G)

end Conway99.Correspondence
