module

public import Conway99.ContactBounds

@[expose] public section
set_option autoImplicit false

namespace Conway99.Ternary.Star

open Finset Diagonal

variable {V : Type*} [Fintype V] [DecidableEq V] {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
  {x y z a b u v w : V} {W : Type*} [AddCommGroup W] [Module (ZMod 3) W] [Fintype W]

variable (F : Star G x W)
open Plane
open scoped Classical
attribute [local instance] dualType

variable (d : Module.finrank (ZMod 3) W = 3)
include d

lemma six_inactive (s : F.active.card = 78) : False := by
  have b (l : Form W) (m : l ∈ points (Form W)) : F.contacts l ≤ 1 := by
    have e := mem_points.mp m
    have := F.total_eq d
    have := F.score_nonneg l
    have := F.score_le l
    have := F.score_eq d e
    exact F.contacts_three e (by omega)
  have c := sum_le_sum b
  rw [F.contacts_total,sum_const,smul_eq_mul,dual_count d] at c
  have q : F.inactive.card = 6 := by have := F.inactive_eq; omega
  have h := F.hole_lower (by omega) (by omega)
  rw [q] at h
  omega

lemma four_inactive (s : F.active.card = 80) :
    ∃ l : Form W, l ≠ 0 ∧ (F.fiber l).card = 4 ∧ 4 ≤ F.contacts l := by
  by_contra! h
  have b (l : Form W) (m : l ∈ points (Form W)) :
      8 * (F.contacts l : ℤ) ≤ F.score l ^ 2 - 10 * F.score l + 24 := by
    have e := mem_points.mp m
    have a := F.small_score d s e
    have r := F.score_eq d e
    have u : F.score l ^ 2 - 10 * F.score l + 24 =
        4 * ((F.fiber l).card : ℤ) ^ 2 - 12 * (F.fiber l).card + 8 := by
      rw [show F.score l = 8 - 2 * (F.fiber l).card by omega]
      ring
    rw [u]
    rcases (by omega : (F.fiber l).card = 2 ∨ (F.fiber l).card = 3 ∨ (F.fiber l).card = 4)
      with g|g|g
    · rw [g, F.contacts_two e g]
      norm_num
    · have := F.contacts_three e g
      rw [g]
      norm_num
      omega
    · have := h l e g
      rw [g]
      norm_num
      omega
  have c := sum_le_sum b
  rw [← mul_sum, ← Nat.cast_sum,F.contacts_total, F.small_moment d s] at c
  have q : F.inactive.card = 4 := by have := F.inactive_eq; omega
  have r := F.hole_lower (by omega) (by omega)
  rw [q] at r
  omega

theorem plane_alternative :
    (F.active.card = 84 ∧ ∃ l : Form W, l ≠ 0 ∧ (F.fiber l).card = 3) ∨
    (F.inactive.card = 4 ∧ ∃ l : Form W, l ≠ 0 ∧ (F.fiber l).card = 4 ∧ 4 ≤ F.contacts l) := by
  by_cases a : F.active.card = 84
  · exact Or.inl ⟨a,F.full_three d a⟩
  have := F.active_min d.ge
  have := F.active_even
  have := F.inactive_eq
  obtain ⟨y,m⟩ := card_pos.mp (by omega : 0 < F.inactive.card)
  have := F.inactive_size m
  have n : F.active.card ≠ 78 := F.six_inactive d
  have p : F.active.card = 80 := by omega
  exact Or.inr ⟨by omega,F.four_inactive d p⟩

end Conway99.Ternary.Star
