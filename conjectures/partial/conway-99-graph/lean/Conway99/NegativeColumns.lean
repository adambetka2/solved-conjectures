module

public import Conway99.PairCutTips

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Matrix Module TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {H : Submodule ℚ (V → ℚ)} {S : Submodule ℚ (Matrix V V ℚ)} {i j : V}

def NegativeColumnBound : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj],
    G.IsSRGWith 99 14 1 2 → ∀ H : Submodule ℚ (V → ℚ), H ≤ eigenspaceF G →
    ∀ S : Submodule ℚ (Matrix V V ℚ),
      (∀ X ∈ S, X.IsSymm ∧ (∀ i, X i i = 0) ∧ (∀ i j, G.Adj i j → X i j = 0) ∧
        ∀ j, X.col j ∈ H) →
      finrank ℚ S ≤ (finrank ℚ H - 2).choose 2

end Conway99.Correspondence
