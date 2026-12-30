module

public import Conway99.OuterPeriods

@[expose] public section
set_option autoImplicit false

namespace Conway99.Correspondence

open Finset Module Matrix Transport TriangleForest

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {S T : Finset V} {X : Matrix V V ℚ}

def commonMissed (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Finset V)) :
    Submodule ℚ (Matrix V V ℚ) :=
  periodSpace G ⊓ ⨅ T ∈ F, missedPeriods G T

lemma common_missed_iff {F : Finset (Finset V)} :
    X ∈ commonMissed G F ↔ X ∈ periodSpace G ∧ ∀ T ∈ F, X ∈ missedPeriods G T := by
  simp [commonMissed]

lemma missed_step (h : G.IsSRGWith 99 14 1 2) (t : G.IsNClique 3 T)
    {M : Submodule ℚ (Matrix V V ℚ)} (s : M ≤ periodSpace G) :
    finrank ℚ M ≤ 100 + finrank ℚ ↥(M ⊓ missedPeriods G T) := by
  have a := restrict_rank M (outerEvaluation G T)
  have b := Submodule.finrank_mono (Submodule.map_mono (f := outerEvaluation G T) s)
  have c := outer_period_rank h t
  have e : M ⊓ missedPeriods G T = M ⊓ LinearMap.ker (outerEvaluation G T) := by
    rw [missedPeriods,← inf_assoc,inf_eq_left.mpr s]
  rw [e]
  omega

theorem common_missed_bound (h : G.IsSRGWith 99 14 1 2) (F : Finset (Finset V))
    (t : ∀ T ∈ F, G.IsNClique 3 T) :
    finrank ℚ (squareSpace G) + finrank ℚ (edgeKernel G) ≤
      298 + 100 * F.card + finrank ℚ (commonMissed G F) := by
  induction F using Finset.induction_on with
  | empty =>
    have p := period_rank h
    have e : commonMissed G ∅ = periodSpace G := by
      ext X
      simp [common_missed_iff]
    rw [e,card_empty]
    omega
  | insert T F n r =>
    have a := r fun S m => t S (mem_insert_of_mem m)
    have b := missed_step h (t T (mem_insert_self T F)) (show commonMissed G F ≤ periodSpace G from
      inf_le_left)
    have e : commonMissed G F ⊓ missedPeriods G T = commonMissed G (insert T F) := by
      ext X
      simp only [Submodule.mem_inf,common_missed_iff,forall_mem_insert]
      tauto
    rw [e] at b
    rw [card_insert_of_notMem n]
    omega

theorem missed_pair_bound (h : G.IsSRGWith 99 14 1 2) (s : G.IsNClique 3 S)
    (t : G.IsNClique 3 T) :
    finrank ℚ (squareSpace G) + finrank ℚ (edgeKernel G) ≤
      498 + finrank ℚ ↥(missedPeriods G S ⊓ missedPeriods G T) := by
  have a := missed_step h t (show missedPeriods G S ≤ periodSpace G from inf_le_left)
  have b := outer_square_bound h s
  omega

end Conway99.Correspondence
