module

public import Conway99.DihedralLines

@[expose] public section
set_option autoImplicit false

namespace Conway99

section MathlibGroup

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem not_commute_graphAut_of_order_two_three (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (a b : H ≃g H) (ha : orderOf a = 2) (hb : orderOf b = 3) :
    ¬ Commute a b := by
  intro hcomm
  refine not_commute_of_order_two_three (isConway99_ofMathlib H h) ((autMulEquiv H).symm a)
    ((autMulEquiv H).symm b) ?_ ?_ (hcomm.map (autMulEquiv H).symm)
  · rw [MulEquiv.orderOf_eq]
    exact ha
  · rw [MulEquiv.orderOf_eq]
    exact hb

theorem not_isCyclic_graphAut_of_card_six (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (h6 : Nat.card (H ≃g H) = 6) : ¬ IsCyclic (H ≃g H) := by
  intro hcyc
  have hcyc' : IsCyclic (SimpleGraph.Aut (SimpleGraph.ofMathlib H)) :=
    isCyclic_of_surjective (autMulEquiv H).symm.toMonoidHom (autMulEquiv H).symm.surjective
  refine not_isCyclic_of_card_six (isConway99_ofMathlib H h) ?_ hcyc'
  rw [Nat.card_congr (autMulEquiv H).toEquiv]
  exact h6

theorem card_graphAut_le_three_of_commutative (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (hcomm : ∀ a b : H ≃g H, a * b = b * a) :
    Nat.card (H ≃g H) ≤ 3 := by
  rw [← Nat.card_congr (autMulEquiv H).toEquiv]
  refine card_aut_le_three_of_commutative (isConway99_ofMathlib H h) ?_
  intro a b
  apply (autMulEquiv H).injective
  rw [map_mul, map_mul]
  exact hcomm _ _

theorem exists_pairData_of_graphAut (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (a c : H ≃g H) (ha : orderOf a = 2) (hc : orderOf c = 3) :
    ∃ (P M : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ) (E : ℕ), PairData P M T E := by
  refine exists_pairData (isConway99_ofMathlib H h) ((autMulEquiv H).symm a)
    ((autMulEquiv H).symm c) ?_ ?_
  · rw [MulEquiv.orderOf_eq]
    exact ha
  · rw [MulEquiv.orderOf_eq]
    exact hc

theorem card_graphAut_le_three_of_pairData_false (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2)
    (hno : ∀ (P M : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ) (E : ℕ), ¬ PairData P M T E) :
    Nat.card (H ≃g H) ≤ 3 := by
  rw [← Nat.card_congr (autMulEquiv H).toEquiv]
  exact card_aut_le_three_of_pairData_false (isConway99_ofMathlib H h) hno

theorem exists_pairData_zero_of_graphAut (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) (a c : H ≃g H) (ha : orderOf a = 2) (hc : orderOf c = 3) :
    ∃ (P M : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ), PairData P M T 0 ∧ ∑ a, P a a = 6 := by
  refine exists_pairData_zero (isConway99_ofMathlib H h) ((autMulEquiv H).symm a)
    ((autMulEquiv H).symm c) ?_ ?_
  · rw [MulEquiv.orderOf_eq]
    exact ha
  · rw [MulEquiv.orderOf_eq]
    exact hc

theorem card_graphAut_le_three_of_pairData_zero_false (H : _root_.SimpleGraph V)
    [DecidableRel H.Adj] (h : H.IsSRGWith 99 14 1 2)
    (hno : ∀ (P M : Fin 16 → Fin 16 → ℕ) (T : Fin 16 → ℕ),
      PairData P M T 0 → ∑ a, P a a ≠ 6) :
    Nat.card (H ≃g H) ≤ 3 := by
  rw [← Nat.card_congr (autMulEquiv H).toEquiv]
  exact card_aut_le_three_of_pairData_zero_false (isConway99_ofMathlib H h) hno

end MathlibGroup

end Conway99
