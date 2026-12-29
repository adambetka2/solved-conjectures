module

public import Frankl.PairCriterion

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

variable {S T P Q : Finset α} {D E H : Finset (Finset α)}

variable {ι : Type u} [Fintype ι] {C : ι → Finset (Finset α)}

namespace Refinement

def indexed (F : Finset (Finset α)) (W : Finset α) (A : F) := part F W A

theorem indexed_size (F : Finset (Finset α)) (W : Finset α) :
    logTotal (indexed F W) = size F W := by
  exact sum_finset_coe (fun A => log (part F W A).card) F

theorem indexed_pairs (F : Finset (Finset α)) (W : Finset α) :
    pairTotal (indexed F W) = pairs F W := by
  unfold pairTotal indexed pairs
  rw [← sum_finset_coe (fun A => ∑ B ∈ F, log (part F W A ⊻ part F W B).card) F]
  exact sum_congr rfl fun A _ =>
    sum_finset_coe (fun B => log (part F W A ⊻ part F W B).card) F

theorem indexed_sum (F : Finset (Finset α)) (W : Finset α) (x : α) :
    ∑ A, frequency (indexed F W A) x = degree F x := by
  have he (D : Finset (Finset α)) :
      (∑ A ∈ D, (if x ∈ A then 1 else 0 : ℝ)) = degree D x := sum_boole _ _
  have hs : (∑ A, frequency (indexed F W A) x) =
      ∑ A ∈ F, frequency (part F W A) x :=
    sum_finset_coe (fun A => frequency (part F W A) x) F
  rw [hs, ← he F, ← fibre_sum F W, ← fibre_sum F W (fun A => (if x ∈ A then 1 else 0 : ℝ))]
  refine sum_congr rfl fun L hl => ?_
  obtain ⟨A, ha, rfl⟩ := mem_image.mp hl
  have hn : (0 : ℝ) < (lifts F W (A ∩ W)).card :=
    Nat.cast_pos.mpr <| card_pos.mpr (nonempty ha W)
  rw [sum_congr rfl (g := fun _ => frequency (lifts F W (A ∩ W)) x)
    (fun B hb => by rw [part_eq hb]), sum_const, nsmul_eq_mul, he, frequency]
  field_simp

theorem witness (hc : Counterexample F) (hn : energy F W < 0) : PairWitness (indexed F W) := by
  refine ⟨fun i => nonempty i.2 _, fun i => closed hc.closed _ _, fun x => ?_, ?_⟩
  · rw [indexed_sum, Fintype.card_coe]
    exact_mod_cast (hc.small x).le
  · rw [indexed_pairs, indexed_size, Fintype.card_coe]
    exact sub_neg.mp hn

end Refinement

theorem Counterexample.pair (hc : Counterexample F) : ∃ W, PairWitness (Refinement.indexed F W) := by
  obtain ⟨x, hx⟩ := hc.used
  exact ⟨{x}, Refinement.witness hc (Refinement.point_negative hc.closed hx (hc.small x))⟩

theorem PairCriterion.conjecture (h : PairCriterion.{u}) : Conjecture.{u} := by
  apply conjecture_iff.mpr
  intro β _ D hc
  obtain ⟨W, hw⟩ := hc.toCounterexample.pair
  exact hw.gap.not_ge (h _ _ _ hw.inhabited hw.closed hw.small)

end Frankl
