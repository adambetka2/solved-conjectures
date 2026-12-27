module

public import FirstFailure
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
set_option autoImplicit false

open YMMassGap YMMassGap.VolumeGap

namespace Results.YMFirstFailure

theorem small_at_large_time {β : ℝ} (hβ : 0 ≤ β) (h : Small β) (N : ℕ) :
    ∃ t : ℕ, 3 ≤ t ∧ N ≤ t ∧ rectDefect t β ≤ 97 / 100000 := by
  induction N with
  | zero =>
    obtain ⟨t, ht, hd⟩ := h
    exact ⟨4 * t, by omega, by omega, defect_improve hβ ht hd⟩
  | succ N ih =>
    obtain ⟨t, ht, hN, hd⟩ := ih
    exact ⟨4 * t, by omega, by omega, defect_improve hβ ht (hd.trans (by norm_num))⟩

def SlopeBound (c : ℝ) : Prop := ∃ (M ε : ℝ) (N : ℕ), 0 < ε ∧ ∀ t : ℕ, N ≤ t → 3 ≤ t → ∀ β : ℝ,
  c - ε ≤ β → β ≤ c → rectDefect t β ≤ 1 / 1000 → deriv (rectDefect t) β ≤ M

theorem small_of_slopeBound (h : ∀ c : ℝ, 3 / 5 < c → SlopeBound c) : ∀ β, 0 ≤ β → Small β := by
  rcases small_or_first_failure with hs | ⟨c, hc, hbelow, hfail⟩
  · exact hs
  exfalso
  obtain ⟨M, ε, N, hε, hM⟩ := h c hc
  let R : ℝ := |M| + 1
  have hR : 0 < R := by positivity
  have hMR : M < R := (le_abs_self M).trans_lt (lt_add_one _)
  let d : ℝ := min (min ε (1 / 10)) (1 / (100000 * R))
  have hd : 0 < d := lt_min (lt_min hε (by norm_num)) (by positivity)
  have hdε : d ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hd1 : d ≤ 1 / 10 := (min_le_left _ _).trans (min_le_right _ _)
  have hdR : R * d ≤ 1 / 100000 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hR.le).trans (le_of_eq ?_)
    field_simp
  obtain ⟨t, ht, hN, hsmall⟩ := small_at_large_time (by linarith) (hbelow (c - d) (by linarith) (by linarith)) N
  have : NeZero t := ⟨by omega⟩
  have hdiff : ∀ x, HasDerivAt (rectDefect t) (deriv (rectDefect t) x) x := fun x =>
    (rectDefect_deriv t x).differentiableAt.hasDerivAt
  have key := image_le_of_deriv_right_lt_deriv_boundary (f := rectDefect t) (f' := deriv (rectDefect t))
    (a := c - d) (b := c) (B := fun x => 97 / 100000 + R * (x - (c - d))) (B' := fun _ => R)
    (fun x _ => (hdiff x).continuousAt.continuousWithinAt) (fun x _ => (hdiff x).hasDerivWithinAt)
    (by simpa using hsmall)
    (fun x => by simpa using (((hasDerivAt_id x).sub_const (c - d)).const_mul R).const_add (97 / 100000 : ℝ))
    (fun x hx heq => by
      refine (hM t hN ht x (by linarith [hx.1]) hx.2.le ?_).trans_lt hMR
      rw [heq]
      nlinarith [mul_le_mul_of_nonneg_left (by linarith [hx.2] : x - (c - d) ≤ d) hR.le])
    (Set.right_mem_Icc.mpr (by linarith))
  have := hfail t ht
  have e : R * (c - (c - d)) = R * d := by ring
  simp only [e] at key
  linarith

theorem slope_eq (t : ℕ) [NeZero t] (β : ℝ) :
    have : NeZero (3 * t) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne t)⟩
    have : NeZero (2 * t) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne t)⟩
    deriv (rectDefect t) β = 324 * (t : ℝ) ^ 4 * (meanRect (3 * t) (3 * t) (3 * t) t β -
      meanRect (3 * t) (3 * t) (3 * t) (2 * t) β) := (rectDefect_deriv t β).deriv

end Results.YMFirstFailure
