module

public import Conway99.MathlibStatement
public import Mathlib.Algebra.Order.Group.End

@[expose] public section
set_option autoImplicit false

namespace Conway99

variable {V : Type*}

def autMulEquiv (H : _root_.SimpleGraph V) :
    SimpleGraph.Aut (SimpleGraph.ofMathlib H) ≃* (H ≃g H) where
  toFun σ := { toEquiv := σ.toEquiv, map_rel_iff' := σ.map_rel_iff' }
  invFun f := { toEquiv := f.toEquiv, map_rel_iff' := f.map_rel_iff' }
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable [Fintype V] [DecidableEq V]

theorem isConway99_ofMathlib (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) : IsConway99 (SimpleGraph.ofMathlib H) :=
  (isStronglyRegular_iff_isSRGWith (SimpleGraph.ofMathlib H) 99 14 1 2).mpr h

end Conway99
