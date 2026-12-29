module

public import Frankl.SymmetricSums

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

open Equiv

variable [DecidableEq ι] {i j k a b c : ι}

theorem pair_gap (f : ι → ℝ) (g : ι → ι → ℝ)
    (hd : ∀ a, g a a = f a) (hg : (∑ a, ∑ b, g a b) < Fintype.card ι * ∑ a, f a)
    (hi : i ≠ j) :
    (∑ σ : Perm ι, g (σ i) (σ j)) < ∑ σ : Perm ι, f (σ i) := by
  by_contra! h
  have he : ∀ a b, (∑ σ : Perm ι, f (σ a)) ≤ ∑ σ : Perm ι, g (σ a) (σ b) := by
    intro a b
    by_cases hab : a = b
    · simp [hab, hd]
    rw [← same_single f i a, ← same_pair g hi hab]
    exact h
  have hu := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun b _ => he a b
  simp only [perm_pairs, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, perm_total] at hu
  rw [mul_left_comm] at hu
  exact hg.not_ge (le_of_mul_le_mul_left hu (Nat.cast_pos.mpr Fintype.card_pos))

theorem count_two (hm : 3 ≤ Fintype.card ι) (a : ι) (v : ℝ) (g : ι → ι → ℝ)
    (hn : ∀ b c, 0 ≤ g b c) (hg : ∀ b c, a ≠ b → a ≠ c → b ≠ c → v ≤ g b c) :
    ((Fintype.card ι : ℝ) - 1) * (Fintype.card ι - 2) * v ≤
      ∑ b, ∑ c, g b c := by
  have hl : ∑ _b ∈ univ.erase a, ((Fintype.card ι : ℝ) - 2) * v ≤
      ∑ b ∈ univ.erase a, ∑ c, g b c := by
    refine sum_le_sum fun b hb => ?_
    have he : ∑ _c ∈ (univ.erase a).erase b, v ≤ ∑ c, g b c := by
      refine le_trans (sum_le_sum (g := g b) ?_)
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun c _ _ => hn b c))
      intro c hc
      exact hg b c (mem_erase.mp hb).1.symm (mem_erase.mp (mem_erase.mp hc).2).1.symm
        (mem_erase.mp hc).1.symm
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem hb, card_erase_of_mem (mem_univ _),
      card_univ, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at he
    linarith
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
    Nat.cast_sub (by omega), Nat.cast_one, ← mul_assoc] at hl
  exact hl.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun b _ _ => sum_nonneg fun c _ => hn b c))

theorem triple_gap (hm : 3 ≤ Fintype.card ι) (f : ι → ℝ) (g : ι → ι → ι → ℝ)
    (hn : ∀ a b c, 0 ≤ g a b c)
    (hg : (∑ a, ∑ b, ∑ c, g a b c) <
      ((Fintype.card ι : ℝ) - 1) * (Fintype.card ι - 2) * ∑ a, f a)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∑ σ : Perm ι, g (σ i) (σ j) (σ k)) < ∑ σ : Perm ι, f (σ i) := by
  by_contra! h
  have he : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      (∑ σ : Perm ι, f (σ a)) ≤ ∑ σ : Perm ι, g (σ a) (σ b) (σ c) := by
    intro a b c hab hac hbc
    rw [← same_single f i a, ← same_triple g hij hik hjk hab hac hbc]
    exact h
  have hu := sum_le_sum (s := univ) fun a _ => count_two hm a _
    (fun b c => ∑ σ : Perm ι, g (σ a) (σ b) (σ c))
    (fun b c => sum_nonneg fun _ _ => hn _ _ _) (he a)
  rw [perm_triples, ← mul_sum, perm_total, mul_left_comm] at hu
  exact hg.not_ge (le_of_mul_le_mul_left hu (Nat.cast_pos.mpr Fintype.card_pos))

end Phase

end Frankl
