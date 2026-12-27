module

public import Conway99.MathlibStatement
public import Mathlib.Algebra.Order.Group.End
public import Conway99.NineSubgroups

@[expose] public section
set_option autoImplicit false

namespace Conway99

section MathlibAutomorphisms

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

theorem card_graphAut_dvd_54 (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) : Nat.card (H ≃g H) ∣ 54 := by
  rw [← Nat.card_congr (autMulEquiv H).toEquiv]
  exact card_aut_dvd_54 (isConway99_ofMathlib H h)

theorem orderOf_graphAut_mem (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (σ : H ≃g H) : orderOf σ ∈ ({1, 2, 3, 6} : Finset ℕ) := by
  rw [← MulEquiv.orderOf_eq (autMulEquiv H).symm σ]
  exact orderOf_mem (isConway99_ofMathlib H h) _

theorem card_graphAut_dvd_18 (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) : Nat.card (H ≃g H) ∣ 18 := by
  rw [← Nat.card_congr (autMulEquiv H).toEquiv]
  exact card_aut_dvd_18 (isConway99_ofMathlib H h)

theorem exists_fixed_graphAut_of_card_nine (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (K : Subgroup (H ≃g H)) (hK : Nat.card K = 9) :
    ∃ g ∈ K, g ≠ 1 ∧ ∃ v, g v = v := by
  have hcard : Nat.card (K.map (autMulEquiv H).symm.toMonoidHom) = 9 := by
    rw [Subgroup.card_map_of_injective (autMulEquiv H).symm.injective, hK]
  obtain ⟨g, hg, hg1, v, hv⟩ :=
    exists_fixed_of_card_nine (isConway99_ofMathlib H h) _ hcard
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hg
  refine ⟨x, hx, fun h1 => hg1 ?_, v, hv⟩
  rw [h1]
  exact map_one _

theorem card_graphAut_dvd_six (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) : Nat.card (H ≃g H) ∣ 6 := by
  rw [← Nat.card_congr (autMulEquiv H).toEquiv]
  exact card_aut_dvd_six (isConway99_ofMathlib H h)

end MathlibAutomorphisms

end Conway99
