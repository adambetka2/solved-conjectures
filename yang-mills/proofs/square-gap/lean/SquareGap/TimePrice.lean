module

public import SquareGap.FieldClasses

@[expose] public section
set_option autoImplicit false

open YMMassGap.QuantumRigidity.DobrushinParamagneticShift

namespace Results.YMSquareBound

def level (β t₀ t₁ : ℚ) (n k : ℕ) : ℚ := t₀ - t₁ * (5 * β * (k + 1) / n) ^ 2

def GridOk (β t₀ t₁ : ℚ) (n : ℕ) : Prop := ∀ k < n, 0 < level β t₀ t₁ n k ∧
  (β - level β t₀ t₁ n k) ^ 2 ≤ level β t₀ t₁ n k ^ 2 * (9 + max (5 * β * k / n - β) 0 ^ 2)

instance (β t₀ t₁ : ℚ) (n : ℕ) : Decidable (GridOk β t₀ t₁ n) := by unfold GridOk; infer_instance

lemma exists_step {M ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ M) {n : ℕ} (hn : 0 < n) :
    ∃ k < n, M * k / n ≤ ρ ∧ ρ ≤ M * (k + 1) / n := by
  have n0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have key : ∀ j : ℕ, 0 < j → ρ ≤ M * j / n → ∃ k < j, M * k / n ≤ ρ ∧ ρ ≤ M * (k + 1) / n := fun j => by
    induction j with
    | zero => exact fun h => absurd h (lt_irrefl 0)
    | succ j ih =>
      intro _ hj
      push_cast at hj
      rcases le_total ρ (M * j / n) with h | h
      · rcases Nat.eq_zero_or_pos j with rfl | hj0
        · refine ⟨0, Nat.one_pos, ?_, by simpa using hj⟩
          simpa using h0
        · obtain ⟨k, hk, h2⟩ := ih hj0 h
          exact ⟨k, hk.trans (Nat.lt_succ_self j), h2⟩
      · exact ⟨j, Nat.lt_succ_self j, h, hj⟩
  exact key n hn (by rw [mul_div_assoc, div_self n0.ne', mul_one]; exact h1)

lemma cap_level {β t x : ℝ} (t0 : 0 < t) (h : (β - t) ^ 2 ≤ t ^ 2 * (9 + x ^ 2)) : β * cap x ≤ t := by
  have h1 : β - t ≤ t * √(9 + x ^ 2) := by
    refine (le_abs_self _).trans ((Real.abs_le_sqrt h).trans (le_of_eq ?_))
    rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq t0.le]
  unfold cap
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  linarith

theorem time_price {β t₀ t₁ : ℚ} {n : ℕ} (hn : 0 < n) (t0 : 0 ≤ t₁) (ok : GridOk β t₀ t₁ n) {b ρ : ℝ}
    (hb : 0 ≤ b) (hbβ : b ≤ β) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 5 * β) : b * cap (max (ρ - b) 0) ≤ t₀ - t₁ * ρ ^ 2 := by
  obtain ⟨k, hk, lo, hi⟩ := exists_step h0 h1 hn
  obtain ⟨pos, sq⟩ := ok k hk
  have t0' : (0 : ℝ) ≤ t₁ := by exact_mod_cast t0
  have pos' : (0 : ℝ) < (level β t₀ t₁ n k : ℚ) := by exact_mod_cast pos
  have sq' : ((β : ℝ) - (level β t₀ t₁ n k : ℚ)) ^ 2 ≤ ((level β t₀ t₁ n k : ℚ) : ℝ) ^ 2 *
      (9 + max (5 * (β : ℝ) * k / n - β) 0 ^ 2) := by exact_mod_cast sq
  have h2 := cap_level pos' sq'
  have h3 : cap (max (ρ - b) 0) ≤ cap (max (5 * (β : ℝ) * k / n - β) 0) :=
    cap_anti (le_max_right _ _) (max_le_max (by linarith) le_rfl)
  have e : ((level β t₀ t₁ n k : ℚ) : ℝ) = t₀ - t₁ * (5 * β * (k + 1) / n) ^ 2 := by unfold level; push_cast; ring
  calc b * cap (max (ρ - b) 0) ≤ β * cap (max (5 * (β : ℝ) * k / n - β) 0) :=
        mul_le_mul hbβ h3 (cap_pos _).le (hb.trans hbβ)
    _ ≤ _ := h2
    _ = t₀ - t₁ * (5 * β * (k + 1) / n) ^ 2 := e
    _ ≤ t₀ - t₁ * ρ ^ 2 := by
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hi 2) t0'
        linarith

end Results.YMSquareBound
