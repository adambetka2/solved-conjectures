module

public import Frankl.TripleSum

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


theorem scale_gap {n a b l : ℝ} (hn : 64 ≤ n) (ha : 0 ≤ a) (hb : 128 * a < b)
    (hl : n * b ≤ l) :
    (3 * n + 1)^3 * a + (2 * n + 1)^3 * b < (3 * n + 1 - 1) * (3 * n + 1 - 2) * l := by
  have hn' : 0 < n := by linarith
  have hb' : 0 < b := by linarith
  have h₁ : (3 * n + 1)^3 * a ≤ 64 * n^3 * a := by
    rw [show (64 : ℝ) * n^3 = (4 * n)^3 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) ha
  have h₂ : (n^3 : ℝ) < 2 * ((3 * n + 1 - 1) * (3 * n + 1 - 2) * n - (2 * n + 1)^3) := by
    have hu : 64 * n^2 ≤ n^3 := by simpa [pow_succ', mul_assoc] using
      (mul_le_mul_of_nonneg_right hn (sq_nonneg n))
    have hv : n ≤ n^2 := by nlinarith
    linarith
  have h₃ : 0 ≤ (3 * n + 1 - 1) * (3 * n + 1 - 2) :=
    mul_nonneg (by linarith) (by linarith)
  linarith [mul_lt_mul_of_pos_left hb (show 0 < n^3 by positivity),
    mul_lt_mul_of_pos_right h₂ hb', mul_le_mul_of_nonneg_left hl h₃]

theorem total_nonneg (h : PairWitness C) : 0 ≤ logTotal C := by
  unfold logTotal
  exact sum_nonneg fun i _ => log_nonneg (by exact_mod_cast card_pos.mpr (h.inhabited i))

theorem index_pos (h : PairWitness C) : 0 < Fintype.card ι := by
  by_contra! h₀
  have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
  simpa [logTotal, pairTotal] using h.gap

theorem padded_triple_gap (h : PairWitness C) (hr : 64 ≤ r)
    (hv : 128 * T.card < V.card) :
    tripleTotal (ι := Slots ι r) (screen T V) <
      ((Fintype.card (Slots ι r) : ℝ) - 1) * (Fintype.card (Slots ι r) - 2) *
      logTotal (padded C r V) := by
  rw [screen_sum, slots_real, padded_log h]
  apply scale_gap
  · have hm : 64 ≤ Fintype.card ι * r :=
      hr.trans (Nat.le_mul_of_pos_left _ (index_pos h))
    exact_mod_cast hm
  · positivity
  · have h' : (128 : ℝ) * T.card < V.card := by exact_mod_cast hv
    have hh := mul_lt_mul_of_pos_right h' (log_pos (by norm_num : (1 : ℝ) < 2))
    simpa [mul_assoc] using hh
  · exact le_add_of_nonneg_left (mul_nonneg (by positivity) (total_nonneg h))

end Phase

end Frankl
