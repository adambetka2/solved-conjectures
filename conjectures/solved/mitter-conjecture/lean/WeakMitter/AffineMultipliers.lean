module

public import WeakMitter.Observation
public import WeakMitter.Reduction

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


theorem mitter : MitterConjecture := weak_implies_strong weak_mitter

end WeakMitter
