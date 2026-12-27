module

public import Conway99.SumSort
public import Conway99.SumCases.Rows
public import Conway99.MathlibGroup

@[expose] public section
set_option autoImplicit false

namespace Conway99

namespace SumSearch

theorem search_false : dfs 16 [] = false := by
  have h1 : dfs 16 [] = ((step []).any fun r => dfs 15 ([] ++ [r])) := rfl
  have h2 : dfs 15 [row0] = ((step [row0]).any fun r => dfs 14 ([row0] ++ [r])) := rfl
  rw [h1, step_nil]
  simp only [List.any_cons, List.any_nil, Bool.or_false, List.nil_append]
  rw [h2, step_one, List.any_eq_false]
  intro r hr
  simp only [List.cons_append, List.nil_append]
  rw [second_false r hr]
  exact Bool.false_ne_true

end SumSearch

theorem SumData.zero_false {R : Fin 16 → Fin 16 → ℕ} {T : Fin 16 → ℕ} (h : SumData R T 0) :
    False := by
  obtain ⟨M, hM⟩ := h.exists_canon
  exact SumSearch.not_canon SumSearch.search_false M hM

section GroupThree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem orderOf_two_three_false (hG : IsConway99 G) (a c : SimpleGraph.Aut G)
    (ha : orderOf a = 2) (hc : orderOf c = 3) : False := by
  obtain ⟨R, T, h⟩ := exists_sumData_zero hG a c ha hc
  exact h.zero_false

theorem card_aut_le_three (hG : IsConway99 G) : Nat.card (SimpleGraph.Aut G) ≤ 3 :=
  card_aut_le_three_of_sumData_zero_false hG fun _ _ h => h.zero_false

theorem card_aut_mem_three (hG : IsConway99 G) :
    Nat.card (SimpleGraph.Aut G) ∈ ({1, 2, 3} : Finset ℕ) := by
  have : Finite (SimpleGraph.Aut G) :=
    Finite.of_injective _ (SimpleGraph.Aut.toPermHom_injective G)
  have h1 := card_aut_le_three hG
  have h2 : 0 < Nat.card (SimpleGraph.Aut G) := Nat.card_pos
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem card_graphAut_le_three (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) : Nat.card (H ≃g H) ≤ 3 := by
  rw [← Nat.card_congr (autMulEquiv H).toEquiv]
  exact card_aut_le_three (isConway99_ofMathlib H h)

theorem card_graphAut_mem_three (H : _root_.SimpleGraph V) [DecidableRel H.Adj]
    (h : H.IsSRGWith 99 14 1 2) : Nat.card (H ≃g H) ∈ ({1, 2, 3} : Finset ℕ) := by
  rw [← Nat.card_congr (autMulEquiv H).toEquiv]
  exact card_aut_mem_three (isConway99_ofMathlib H h)

end GroupThree

end Conway99
