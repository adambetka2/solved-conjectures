module

public import Frankl.PaddedFrequencies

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


theorem core_left (r : ℕ) (g : ι → ℝ) :
    ∑ i : Core ι r, g i.1 = 3 * (r : ℝ) * ∑ i, g i := by
  simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum]
  push_cast
  ring

theorem core_right (ι : Type u) [Fintype ι] (r : ℕ) (g : Fin 3 → ℝ) :
    ∑ i : Core ι r, g i.2.2 = (Fintype.card ι : ℝ) * r * ∑ i, g i := by
  simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

theorem expanded_log (h : PairWitness C) (r : ℕ) (V : Finset β) :
    logTotal (expand C r V) =
      3 * (r : ℝ) * logTotal C + (Fintype.card ι : ℝ) * r * (V.card * log 2) := by
  unfold logTotal expand
  simp only [tensor_log (h.inhabited _) (state_nonempty _ _), sum_add_distrib]
  rw [core_left r (fun i => log (C i).card), core_right ι r (fun i => log (state V i).card),
    state_log]

theorem expanded_pair (h : PairWitness C) (r : ℕ) (V : Finset β) :
    pairTotal (expand C r V) = 9 * (r : ℝ)^2 * pairTotal C +
      3 * ((Fintype.card ι : ℝ) * r)^2 * (V.card * log 2) := by
  unfold pairTotal expand
  simp only [tensor_sups, tensor_log ((h.inhabited _).sups (h.inhabited _))
    ((state_nonempty _ _).sups (state_nonempty _ _)), sum_add_distrib]
  have hl (i : Core ι r) : (∑ j : Core ι r, log (C i.1 ⊻ C j.1).card) =
      3 * (r : ℝ) * ∑ j : ι, log (C i.1 ⊻ C j).card :=
    core_left r (fun j => log (C i.1 ⊻ C j).card)
  have hr (i : Core ι r) : (∑ j : Core ι r, log (state V i.2.2 ⊻ state V j.2.2).card) =
      (Fintype.card ι : ℝ) * r * ∑ j, log (state V i.2.2 ⊻ state V j).card :=
    core_right ι r (fun j => log (state V i.2.2 ⊻ state V j).card)
  simp only [hl, hr, ← mul_sum]
  rw [core_left r (fun i => ∑ j, log (C i ⊻ C j).card),
    core_right ι r (fun i => ∑ j, log (state V i ⊻ state V j).card), state_pair]
  ring

theorem padded_log (h : PairWitness C) (r : ℕ) (V : Finset β) :
    logTotal (padded C r V) =
      3 * (r : ℝ) * logTotal C + (Fintype.card ι : ℝ) * r * (V.card * log 2) := by
  rw [← expanded_log h r V]
  simp [logTotal, Fintype.sum_option, padded]

theorem padded_pair (h : PairWitness C) (r : ℕ) (V : Finset β) :
    pairTotal (padded C r V) = 9 * (r : ℝ)^2 * pairTotal C +
      3 * ((Fintype.card ι : ℝ) * r)^2 * (V.card * log 2) + 2 * logTotal (padded C r V) := by
  rw [← expanded_pair h r V, padded_log h, ← expanded_log h r V]
  have hb (D : Finset (Finset (α ⊕ β))) : D ⊻ {∅} = D := by rw [sups_comm, neutral]
  simp only [pairTotal, logTotal, Fintype.sum_option, padded, neutral, hb, card_singleton,
    Nat.cast_one, log_one, sum_add_distrib]
  ring

end Phase

end Frankl
