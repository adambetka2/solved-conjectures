module

public import Frankl.BinaryStates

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


omit [DecidableEq β] in
theorem state_log (V : Finset β) :
    ∑ i, log (state V i).card = V.card * log 2 := by
  simp [Fin.sum_univ_three, state, card_powerset, log_pow]

theorem state_pair (V : Finset β) :
    (∑ i, ∑ j, log (state V i ⊻ state V j).card) = 3 * (V.card * log 2) := by
  have ha (i : Fin 3) : state V 0 ⊻ state V i = state V i := neutral _
  have hb (i : Fin 3) : state V i ⊻ state V 0 = state V i := by rw [sups_comm, ha]
  have hc (i : Fin 3) : state V 2 ⊻ state V i = {V} :=
    force V (state_mem V i) (state_nonempty V i)
  have hd (i : Fin 3) : state V i ⊻ state V 2 = {V} := by rw [sups_comm, hc]
  simp only [Fin.sum_univ_three, ha, hb, hc, hd, Mixture.sups_id (state_closed V 1)]
  simp [state, card_powerset, log_pow]
  ring

theorem empty_frequency (x : β) : frequency {∅} x = 0 := by
  simp [frequency, degree]

theorem state_frequency (V : Finset β) (x : β) :
    2 * ∑ i, frequency (state V i) x ≤ 3 := by
  by_cases hx : x ∈ V
  · have hh : 2 * frequency V.powerset x = 1 := by
      have hp : (0 : ℝ) < V.powerset.card := by simp
      rw [frequency, ← mul_div_assoc, div_eq_iff hp.ne', one_mul]
      exact_mod_cast (power_boolean V).fair hx
    have hf : frequency {V} x = 1 := by simp [frequency, degree, filter_singleton, hx]
    simp only [Fin.sum_univ_three]
    change 2 * (frequency {∅} x + frequency V.powerset x + frequency {V} x) ≤ 3
    rw [empty_frequency, hf]
    linarith
  · have hz (i : Fin 3) : degree (state V i) x = 0 := by
      rw [degree, card_eq_zero, filter_eq_empty_iff]
      exact fun _ ha hx' => hx (mem_powerset.mp (state_mem V i ha) hx')
    simp [frequency, hz]

end Phase

end Frankl
