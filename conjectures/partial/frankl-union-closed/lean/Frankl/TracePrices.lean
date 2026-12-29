module

public import Frankl.BooleanProduct

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

variable {S T P Q : Finset α} {D E H : Finset (Finset α)}

variable {ι : Type*} {I : Finset ι} {C : ι → Finset (Finset α)} {w : ι → ℝ}

theorem BooleanTrace.log_card (h : BooleanTrace D P) :
    log D.card = P.card * log 2 := by
  rw [h.card, Nat.cast_pow, Nat.cast_ofNat, log_pow]

theorem price_total (P : Finset α)
    (hu : ∀ x : α, (∑ i ∈ I, w i) * log 2 ≤ 2 * ∑ i ∈ I, w i * absence (C i) x) :
    (∑ i ∈ I, w i) * (P.card * log 2) ≤ 2 * ∑ i ∈ I, w i * price (C i) P := by
  have he := sum_le_sum (s := P) fun x _ => hu x
  rw [sum_const, nsmul_eq_mul, ← mul_sum, sum_comm] at he
  simp only [price, mul_sum]
  simp only [mul_sum] at he
  apply le_trans _ he
  exact le_of_eq (by ring)

theorem weighted_product (hw : ∀ i ∈ I, 0 ≤ w i)
    (hc : ∀ i ∈ I, 0 < w i → ∃ P, BooleanTrace (C i) P)
    (hu : ∀ x : α, (∑ i ∈ I, w i) * log 2 ≤ 2 * ∑ i ∈ I, w i * absence (C i) x) :
    (∑ i ∈ I, w i) * (∑ i ∈ I, w i * log (C i).card) ≤
      ∑ i ∈ I, ∑ j ∈ I, w i * w j * log (C i ⊻ C j).card := by
  classical
  choose! M hm using hc
  let a := fun i j => w i * w j * price (C j) (M i)
  have he : (∑ i ∈ I, w i) * (∑ i ∈ I, w i * log (C i).card) ≤
      2 * ∑ i ∈ I, ∑ j ∈ I, a i j := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rcases (hw i hi).eq_or_lt with hz | hp
    · simp [← hz, a]
    rw [(hm i hi hp).log_card]
    have hh := mul_le_mul_of_nonneg_left (price_total (M i) hu) hp.le
    rw [mul_left_comm (w i) (∑ i ∈ I, w i), mul_left_comm (w i) 2, mul_sum] at hh
    simpa only [a, mul_assoc] using hh
  refine he.trans ?_
  have hsum : ∑ i ∈ I, ∑ j ∈ I, (a i j + a j i) =
      2 * ∑ i ∈ I, ∑ j ∈ I, a i j := by
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun i j => a j i), two_mul]
  rw [← hsum]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  rcases (hw i hi).eq_or_lt with hz | hp
  · simp [← hz, a]
  rcases (hw j hj).eq_or_lt with hz | hq
  · simp [← hz, a]
  have hv := mul_le_mul_of_nonneg_left
    (boolean_product (hm i hi hp) (hm j hj hq)) (mul_nonneg hp.le hq.le)
  unfold a
  rw [mul_comm (w j) (w i), ← mul_add]
  exact hv

theorem absence_total (hd : D.Nonempty) (x : α) :
    (D.card : ℝ) * absence D x = ((D.card : ℝ) - degree D x) * log 2 := by
  have hp : (0 : ℝ) < D.card := Nat.cast_pos.mpr (card_pos.mpr hd)
  unfold absence
  field_simp

theorem half_cost (hd : 2 * degree D x ≤ D.card) :
    (D.card : ℝ) * log 2 ≤ 2 * (((D.card : ℝ) - degree D x) * log 2) := by
  have hu : 2 * (degree D x : ℝ) ≤ D.card := by exact_mod_cast hd
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (log_nonneg (by norm_num))

end Frankl
