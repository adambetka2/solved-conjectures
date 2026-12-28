module

public import ControlledCurvature.FrameChange
public import Gromov.LocalDecomp.FreeFlatGerm
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

namespace Obstruction

open Finset Gromov.Jets Gromov.LocalDecomp.FreeFlatGerm

abbrev Slot := FreeIdx 5

def slotOrder : Slot ≃ Fin 20 :=
  Fintype.equivOfCardEq (by rw [Fintype.card_sum,symSlot_card,Fintype.card_fin,Fintype.card_fin]; rfl)

def coeffSign (s : ℝ) : SymSlot 5 → ℝ :=
  Sym2.lift ⟨fun i j => reflection s i * reflection s j,fun i j => mul_comm (reflection s i) (reflection s j)⟩

def slotSign (s : ℝ) : Slot → ℝ :=
  Sum.elim (reflection s) (coeffSign s)

lemma mixed_sign (s : ℝ) (i j : Fin 5) : coeffSign s s(i,j) = reflection s i * reflection s j := rfl

private def mixed : Finset (SymSlot 5) :=
  {s(0,2),s(0,3),s(0,4),s(1,2),s(1,3),s(1,4)}

private lemma mixed_prod (n : Index) : ∏ p, coeffSign (sign n) p = 1 := by
  have he : ∏ p ∈ mixed, coeffSign (sign n) p = ∏ p, coeffSign (sign n) p := by
    refine prod_subset (subset_univ _) ?_
    intro p _ hp
    induction p using Sym2.ind with
    | mk i j =>
      rw [mixed_sign]
      fin_cases i <;> fin_cases j <;> first | exact (hp (by decide)).elim |
        simp [reflection,sign_sq]
  rw [← he]
  have hu : ∀ p ∈ mixed, coeffSign (sign n) p = sign n := by
    intro p hp
    simp only [mixed,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mixed_sign,reflection]
  rw [prod_congr rfl hu,prod_const,show mixed.card = 6 by decide]
  rcases sign_cases n with h|h <;> rw [h] <;> norm_num

def reflectSlots (n : Index) : Module.End ℝ (Slot → ℝ) :=
  (Matrix.diagonal (slotSign (sign n))).mulVecLin

lemma reflect_apply (n : Index) (c : Slot → ℝ) (i : Slot) :
    reflectSlots n c i = slotSign (sign n) i * c i :=
  Matrix.mulVec_diagonal (slotSign (sign n)) c i

theorem reflection_det (n : Index) : LinearMap.det (reflectSlots n) = sign n := by
  rw [← LinearMap.det_toMatrix',reflectSlots,Matrix.toMatrix'_mulVecLin,Matrix.det_diagonal,
    Fintype.prod_sum_type]
  change (∏ i, reflection (sign n) i) * (∏ p, coeffSign (sign n) p) = sign n
  rw [mixed_prod,mul_one]
  rcases sign_cases n with h|h <;> norm_num [Fin.prod_univ_succ,reflection,h]

end Obstruction

end Gromov.Controlled
end
