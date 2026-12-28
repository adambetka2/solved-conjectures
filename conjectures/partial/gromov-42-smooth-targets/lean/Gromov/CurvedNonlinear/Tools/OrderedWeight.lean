module

public import Mathlib.Data.Finsupp.PWO
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Gromov.CurvedNonlinear.Tools.SimpleSystem

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Characteristic.Simple

open Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Ambient Ambient.Graded Descent

open scoped Classical

variable {ι : Type} [Fintype ι] [LinearOrder ι]

omit [LinearOrder ι] in
lemma finite_below (S : Set (ι →₀ ℕ)) :
    ∃ B : Finset (ι →₀ ℕ), (∀ x ∈ B, x ∈ S) ∧ ∀ x ∈ S, ∃ y ∈ B, y ≤ x := by
  let T := {x | Minimal (· ∈ S) x}
  have ht : T.Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro x hx y hy hxy hl
    exact hxy (le_antisymm hl (hy.2 hx.1 hl))
  refine ⟨ht.toFinset,fun x hx => (ht.mem_toFinset.mp hx).1,fun x hx => ?_⟩
  obtain ⟨y,hy,hy'⟩ := (Set.isPWO_of_wellQuasiOrderedLE S).exists_le_minimal hx
  exact ⟨y,ht.mem_toFinset.mpr hy',hy⟩

omit [Fintype ι] in
lemma finite_lex (S : Finset (ι →₀ ℕ)) (I : Finset ι) :
    ∃ w : (ι →₀ ℕ) →+ ℕ, ∀ a ∈ S, ∀ b : ι →₀ ℕ, ∀ i ∈ I,
      (∀ j, j < i → a j = b j) → a i < b i → w a < w b := by
  induction I using Finset.induction_on_min with
  | empty => exact ⟨0,fun _ _ _ _ h => by simp at h⟩
  | insert j I hj ih =>
    obtain ⟨w,hw⟩ := ih
    let N := S.sup w + 1
    refine ⟨w + N • FunLike.evalAddMonoidHom (ι →₀ ℕ) j,?_⟩
    intro a ha b i hi he hl
    change w a + N * a j < w b + N * b j
    rcases Finset.mem_insert.mp hi with rfl|hi
    · have h : w a < N := Nat.lt_succ_of_le (Finset.le_sup ha)
      have hd : N * a i + N ≤ N * b i := by
        rw [← Nat.mul_succ];exact Nat.mul_le_mul_left N hl
      omega
    rw [he j (hj i hi)]
    exact Nat.add_lt_add_right (hw a ha b i hi he hl) _

lemma finite_weight (S : Finset (ι →₀ ℕ)) :
    ∃ w : (ι →₀ ℕ) →+ ℕ, (∀ a, a ≠ 0 → 0 < w a) ∧
      ∀ a ∈ S, ∀ b, toDegLex a < toDegLex b → w a < w b := by
  obtain ⟨w,hw⟩ := finite_lex S Finset.univ
  let N := S.sup w + 1
  refine ⟨w + N • Finsupp.degree,?_,?_⟩
  · intro a ha
    change 0 < w a + N * a.degree
    exact Nat.add_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.pos_of_ne_zero
      (mt (Finsupp.degree_eq_zero_iff _).mp ha)))
  intro a ha b hb
  change w a + N * a.degree < w b + N * b.degree
  rcases Finsupp.DegLex.lt_iff.mp hb with h | ⟨he,h⟩
  · have hh : w a < N := Nat.lt_succ_of_le (Finset.le_sup ha)
    have hd : N * a.degree + N ≤ N * b.degree := by
      rw [← Nat.mul_succ];exact Nat.mul_le_mul_left N h
    omega
  obtain ⟨i,hi,hi'⟩ := h
  rw [show a.degree = b.degree from he]
  exact Nat.add_lt_add_right (hw a ha b i (Finset.mem_univ _) hi hi') _

end Gromov.CurvedNonlinear.Characteristic.Simple
end
