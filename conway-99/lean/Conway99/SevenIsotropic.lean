module

public import Mathlib.FieldTheory.ChevalleyWarning
public import Mathlib.Data.ZMod.Basic

@[expose] public section
set_option autoImplicit false

namespace Conway99

open MvPolynomial

theorem exists_isotropic_three (c : Fin 3 → Fin 3 → ZMod 7) :
    ∃ a : Fin 3 → ZMod 7, a ≠ 0 ∧ ∑ k, ∑ l, c k l * a k * a l = 0 := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  set f : MvPolynomial (Fin 3) (ZMod 7) := ∑ k, ∑ l, C (c k l) * X k * X l with hf
  have hdeg : f.totalDegree < Fintype.card (Fin 3) := by
    have h1 : f.totalDegree ≤ 2 := by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
      refine (totalDegree_mul _ _).trans ?_
      have h2 := (totalDegree_mul (C (c k l)) (X k : MvPolynomial (Fin 3) (ZMod 7)))
      rw [totalDegree_C, zero_add] at h2
      have h3 : (X k : MvPolynomial (Fin 3) (ZMod 7)).totalDegree ≤ 1 := by
        rw [totalDegree_X]
      have h4 : (X l : MvPolynomial (Fin 3) (ZMod 7)).totalDegree ≤ 1 := by
        rw [totalDegree_X]
      omega
    simp only [Fintype.card_fin]
    omega
  have h5 := char_dvd_card_solutions 7 hdeg
  have h6 : 0 < Fintype.card { x : Fin 3 → ZMod 7 // eval x f = 0 } :=
    Fintype.card_pos_iff.mpr ⟨⟨0, by simp [hf]⟩⟩
  have h7 : 1 < Fintype.card { x : Fin 3 → ZMod 7 // eval x f = 0 } := by
    obtain ⟨k, hk⟩ := h5
    rcases k with _ | _ | k <;> omega
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card h7
  have hval : ∀ a : Fin 3 → ZMod 7, eval a f = ∑ k, ∑ l, c k l * a k * a l := by
    intro a
    simp [hf, map_sum]
  by_cases hx : (x : Fin 3 → ZMod 7) = 0
  · refine ⟨y, fun h => hxy (Subtype.ext (hx.trans h.symm)), ?_⟩
    rw [← hval]
    exact y.2
  · exact ⟨x, hx, by rw [← hval]; exact x.2⟩

end Conway99
