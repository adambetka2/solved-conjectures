module

public import Frankl.ControlledProducts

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

omit [Fintype ι] in
theorem move_two (h : i ≠ j) (h' : a ≠ b) :
    ∃ e : Perm ι, e i = a ∧ e j = b := by
  let s := Equiv.swap i a
  have he : s i = a := Equiv.swap_apply_left i a
  have hn : a ≠ s j := he ▸ s.injective.ne h
  refine ⟨Equiv.swap (s j) b * s, ?_, ?_⟩
  · rw [Perm.mul_apply, he, Equiv.swap_apply_of_ne_of_ne hn h']
  · rw [Perm.mul_apply, Equiv.swap_apply_left]

omit [Fintype ι] in
theorem move_three (h : i ≠ j) (hi : i ≠ k) (hj : j ≠ k)
    (h' : a ≠ b) (ha : a ≠ c) (hb : b ≠ c) :
    ∃ e : Perm ι, e i = a ∧ e j = b ∧ e k = c := by
  obtain ⟨s, rfl, rfl⟩ := move_two h h'
  refine ⟨Equiv.swap (s k) c * s, ?_, ?_, ?_⟩
  · rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (s.injective.ne hi) ha]
  · rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (s.injective.ne hj) hb]
  · rw [Perm.mul_apply, Equiv.swap_apply_left]

theorem same_single (f : ι → ℝ) (i a : ι) :
    (∑ σ : Perm ι, f (σ i)) = ∑ σ : Perm ι, f (σ a) := by
  have h := Equiv.sum_comp (Equiv.mulRight (Equiv.swap i a)) (fun σ : Perm ι => f (σ i))
  simpa only [Equiv.coe_mulRight, Perm.mul_apply, Equiv.swap_apply_left] using h.symm

theorem same_pair (g : ι → ι → ℝ) (h : i ≠ j) (h' : a ≠ b) :
    (∑ σ : Perm ι, g (σ i) (σ j)) = ∑ σ : Perm ι, g (σ a) (σ b) := by
  obtain ⟨e, rfl, rfl⟩ := move_two h h'
  have he := Equiv.sum_comp (Equiv.mulRight e) (fun σ : Perm ι => g (σ i) (σ j))
  simpa only [Equiv.coe_mulRight, Perm.mul_apply] using he.symm

theorem same_triple (g : ι → ι → ι → ℝ) (h : i ≠ j) (hi : i ≠ k) (hj : j ≠ k)
    (h' : a ≠ b) (ha : a ≠ c) (hb : b ≠ c) :
    (∑ σ : Perm ι, g (σ i) (σ j) (σ k)) = ∑ σ : Perm ι, g (σ a) (σ b) (σ c) := by
  obtain ⟨e, rfl, rfl, rfl⟩ := move_three h hi hj h' ha hb
  have he := Equiv.sum_comp (Equiv.mulRight e) (fun σ : Perm ι => g (σ i) (σ j) (σ k))
  simpa only [Equiv.coe_mulRight, Perm.mul_apply] using he.symm

theorem perm_total (f : ι → ℝ) :
    (∑ a, ∑ σ : Perm ι, f (σ a)) = Fintype.card (Perm ι) * ∑ a, f a := by
  rw [sum_comm]
  simp only [Equiv.sum_comp, sum_const, card_univ, nsmul_eq_mul]

theorem perm_pairs (g : ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ σ : Perm ι, g (σ a) (σ b)) =
      Fintype.card (Perm ι) * ∑ a, ∑ b, g a b := by
  calc
    _ = ∑ a, ∑ σ : Perm ι, ∑ b, g (σ a) (σ b) :=
      sum_congr rfl fun a _ => sum_comm
    _ = _ := by
      simp only [Equiv.sum_comp]
      exact perm_total (fun a => ∑ b, g a b)

theorem perm_triples (g : ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ σ : Perm ι, g (σ a) (σ b) (σ c)) =
      Fintype.card (Perm ι) * ∑ a, ∑ b, ∑ c, g a b c := by
  calc
    _ = ∑ a, ∑ b, ∑ σ : Perm ι, ∑ c, g (σ a) (σ b) (σ c) :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp only [Equiv.sum_comp]
      exact perm_pairs (fun a b => ∑ c, g a b c)

end Phase

end Frankl
