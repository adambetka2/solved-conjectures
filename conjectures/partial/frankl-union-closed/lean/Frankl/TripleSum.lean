module

public import Frankl.PaddedProducts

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


noncomputable def openBit (i : Slots ι r) : ℝ := if forced i then 0 else 1

theorem open_sum (ι : Type u) [Fintype ι] (r : ℕ) :
    ∑ i : Slots ι r, openBit i = 2 * ((Fintype.card ι : ℝ) * r) + 1 := by
  rw [Fintype.sum_option]
  simp only [openBit, forced, decide_eq_true_eq]
  rw [core_right ι r (fun i => (if i = 2 then 0 else 1 : ℝ))]
  norm_num [Fin.sum_univ_three]
  ring

omit [Fintype ι] in
theorem screen_log (T : Finset α) (V : Finset β) (i j k : Slots ι r) :
    log (screen T V i j k).card =
      T.card * log 2 + openBit i * (openBit j * (openBit k * (V.card * log 2))) := by
  have hn : (if (forced i || forced j || forced k) then {V} else V.powerset).Nonempty := by
    split <;> simp
  rw [screen, tensor_log (by simp) hn]
  cases hi : forced i <;> cases hj : forced j <;> cases hk : forced k <;>
    simp [openBit, hi, hj, hk, card_powerset, log_pow]

theorem screen_sum (ι : Type u) [Fintype ι] (r : ℕ) (T : Finset α) (V : Finset β) :
    tripleTotal (ι := Slots ι r) (screen T V) =
      (3 * ((Fintype.card ι : ℝ) * r) + 1)^3 * (T.card * log 2) +
      (2 * ((Fintype.card ι : ℝ) * r) + 1)^3 * (V.card * log 2) := by
  unfold tripleTotal
  simp only [screen_log, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, slots_real,
    ← mul_sum, ← sum_mul, open_sum]
  ring

end Phase

end Frankl
