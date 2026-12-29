module

public import Frankl.TripleGap
public import Frankl.TraceWitness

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

namespace Phase

variable {β : Type u} [DecidableEq β] {V : Finset β} {r : ℕ}


theorem padded_gap (h : PairWitness C) (V : Finset β) :
    ∃ r : ℕ, 64 ≤ r ∧ pairTotal (padded C r V) <
      (Fintype.card (Slots ι r) : ℝ) * logTotal (padded C r V) := by
  let t : ℝ := Fintype.card ι
  let b := V.card * log 2
  have hp : 0 < 9 * (t * logTotal C - pairTotal C) :=
    mul_pos (by norm_num) (sub_pos.mpr h.gap)
  obtain ⟨r, hr⟩ := exists_nat_gt
    (max (64 : ℝ) ((3 * logTotal C + t * b) / (9 * (t * logTotal C - pairTotal C))))
  have hr' : (64 : ℝ) < r := lt_of_le_of_lt (le_max_left _ _) hr
  have hx := (div_lt_iff₀ hp).mp (lt_of_le_of_lt (le_max_right _ _) hr)
  refine ⟨r, by exact_mod_cast hr'.le, ?_⟩
  rw [slots_real, padded_pair h, padded_log h]
  have hy := mul_lt_mul_of_pos_left hx (show 0 < (r : ℝ) by linarith)
  unfold t b at hy
  linarith

theorem buffer (h : PairWitness C) (ht : ∀ i, C i ⊆ T.powerset) (hv : 128 * T.card < V.card) :
    ∃ r : ℕ, Buffered (padded C r V) (screen T V) (tensor T.powerset V.powerset) := by
  obtain ⟨r, hr, hg⟩ := padded_gap h V
  refine ⟨r, screen_control h ht r V, ?_, padded_small h _ _, hg, padded_triple_gap h hr hv⟩
  rw [slots_card]
  have := Nat.le_mul_of_pos_left r (index_pos h)
  omega

end Phase

theorem PairWitness.refutes (h : PairWitness C) : ¬ Conjecture.{u} := by
  let T := univ.biUnion fun i => ground (C i)
  have ht (i : ι) : C i ⊆ T.powerset := by
    intro A ha
    apply mem_powerset.mpr
    exact fun _ hx => mem_biUnion.mpr ⟨i, mem_univ _, mem_subset_ground ha hx⟩
  let V : Finset (ULift.{u} (Fin (128 * T.card + 1))) := univ
  have hv : 128 * T.card < V.card := by simp [V]
  obtain ⟨r, hr⟩ := Phase.buffer h ht hv
  exact hr.refutes

theorem Conjecture.pair (h : Conjecture.{u}) : PairCriterion.{u} := by
  intro β κ _ _ C hn hc hs
  by_contra! hgap
  exact PairWitness.refutes (C := C) ⟨hn, hc, hs, hgap⟩ h

theorem conjecture_iff_pair : Conjecture.{u} ↔ PairCriterion.{u} :=
  ⟨Conjecture.pair, PairCriterion.conjecture⟩

end Frankl
