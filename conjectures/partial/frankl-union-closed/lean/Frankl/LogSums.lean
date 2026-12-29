module

public import Frankl.ProjectionBound
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped FinsetFamily

open Finset

namespace Frankl

universe u

variable {α : Type u} [DecidableEq α] {F G : Finset (Finset α)} {A : Finset α} {x : α}

variable {W B L M R : Finset α} {U : Finset (Finset α)} {y z : α}

open Real

theorem log_cost {p a t : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (ht : 0 < t)
    (hs : 0 < p → 0 < a) :
    p * (log a - log p - log t) ≤ a / t - p := by
  rcases hp.eq_or_lt with he | hp
  · rw [← he, zero_mul, sub_zero]
    exact div_nonneg ha ht.le
  have ha' := hs hp
  have hh := log_le_sub_one_of_pos (div_pos (div_pos ha' hp) ht)
  rw [log_div (div_pos ha' hp).ne' ht.ne', log_div ha'.ne' hp.ne'] at hh
  refine (mul_le_mul_of_nonneg_left hh hp.le).trans_eq ?_
  field_simp

theorem log_budget {ι : Type*} (I : Finset ι) (p a : ι → ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (ha : ∀ i ∈ I, 0 ≤ a i)
    (hs : ∀ i ∈ I, 0 < p i → 0 < a i)
    (ht : 0 < ∑ i ∈ I, p i) :
    (∑ i ∈ I, p i * (log (a i) - log (p i))) ≤
      (∑ i ∈ I, p i) * (log (∑ i ∈ I, a i) - log (∑ i ∈ I, p i)) := by
  obtain ⟨i, hi, hpi⟩ : ∃ i ∈ I, 0 < p i := by
    by_contra! h
    exact ht.not_ge (sum_nonpos h)
  have hb := sum_pos' ha ⟨i, hi, hs i hi hpi⟩
  let t := (∑ i ∈ I, a i) / ∑ i ∈ I, p i
  have ht' : 0 < t := div_pos hb ht
  have he := sum_le_sum (s := I) fun j hj =>
    log_cost (hp j hj) (ha j hj) ht' (hs j hj)
  simp_rw [mul_sub (p _) (_ - _) (log t)] at he
  simp_rw [div_eq_mul_inv (a _) t] at he
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, ← div_eq_mul_inv,
    show (∑ i ∈ I, a i) / t = ∑ i ∈ I, p i from by unfold t; field_simp,
    sub_self, sub_nonpos] at he
  simpa only [t, log_div hb.ne' ht.ne'] using he

noncomputable def splitCost (p q : ℝ) :=
  (p + q) * log (p + q) - p * log p - q * log q

theorem split_log {p q a b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < p → 0 < a) (ht : 0 < q → 0 < b) :
    p * log a + q * log b + splitCost p q ≤ (p + q) * log (a + b) := by
  by_cases hh : 0 < p + q
  · have hn : 0 < a + b := by
      by_cases he : 0 < p
      · exact add_pos_of_pos_of_nonneg (hs he) hb
      · exact add_pos_of_nonneg_of_pos ha (ht (by linarith))
    let t := (a + b) / (p + q)
    have hpos : 0 < t := div_pos hn hh
    have e := add_le_add (log_cost hp ha hpos hs) (log_cost hq hb hpos ht)
    rw [sub_add_sub_comm, ← add_div, show (a+b)/t = p+q by unfold t; field_simp,
      sub_self, show log t = _ from log_div hn.ne' hh.ne'] at e
    unfold splitCost
    linarith
  · have h : p = 0 := by linarith
    have g : q = 0 := by linarith
    simp [h, g, splitCost]

theorem split_lower {p q : ℝ} (hq : 0 ≤ q) (hp : q ≤ p) :
    2 * q * log 2 ≤ splitCost p q := by
  rcases hq.eq_or_lt with h | hq
  · simp [← h, splitCost]
  have hp' : 0 < p := hq.trans_le hp
  have e := split_log (p := q) (q := q) hq.le hq.le hp'.le hq.le (fun _ => hp') (fun _ => hq)
  have he := log_le_log hp' (show p ≤ p + q by linarith)
  have ht := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr he)
  unfold splitCost at *
  rw [← two_mul q, log_mul (by norm_num) hq.ne'] at e
  linarith

end Frankl
