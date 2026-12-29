module

public import Fusion.Transport.Realization

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Filter Topology

variable {a U W χ V H : ℝ} {k n : ℕ}

theorem powers_exist (ha : 0 < a) (hh : 0 < H) (χ V U W : ℝ) :
    ∃ k n, admissible a χ V U W H k n := by
  let c := edgeCost a χ V W H
  let r := max (W ^ 2 + c / 2) (U ^ 2 + 2 * U * velocity χ V U + 8 * c * U ^ 2 / H ^ 2)
  obtain ⟨m, hm⟩ := exists_nat_gt (max 3 (r / a ^ 2 + 1))
  have hm' : (3 : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hn : 3 ≤ m := by exact_mod_cast hm'.le
  have ht : r ≤ (m - 1 : ℝ) * a ^ 2 :=
    (div_le_iff₀ (by positivity)).mp (by linarith [(le_max_right _ _).trans_lt hm])
  have e := (le_max_right _ _).trans ht
  have hu : 8 * c * U ^ 2 ≤ ((m - 1 : ℝ) * a ^ 2 - U ^ 2 - 2 * U * velocity χ V U) * H ^ 2 :=
    (div_le_iff₀ (by positivity)).mp (by linarith)
  refine ⟨m, m, le_trans (by decide : 2 ≤ 3) hn, hn, (le_max_left _ _).trans ht, ?_⟩
  change 8 * m * c * U ^ 2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) m)]

def rise (n : ℕ) (x : ℝ) := max x 0 ^ n

theorem rise_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (rise (n + 2)) ((↑(n+2 : ℕ) : ℝ) * rise (n + 1) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hh : rise (n+1) x = 0 := by simp [rise, max_eq_right hx.le]
    rw [hh, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [rise, max_eq_right (le_of_lt hy)]
  · have h : slope (rise (n+2)) 0 = rise (n+1) := by
      funext y
      rw [slope_def_field]
      rcases le_or_gt y 0 with hy | hy
      · simp [rise, max_eq_right hy]
      · simp only [rise, max_eq_left hy.le, max_self, pow_succ, mul_zero, sub_zero]
        exact mul_div_cancel_right₀ _ hy.ne'
    have hc : Continuous (rise (n+1)) := (continuous_id.max continuous_const).pow _
    rw [hasDerivAt_iff_tendsto_slope, h, show rise (n+1) 0 = 0 by simp [rise], mul_zero]
    exact (show Tendsto (rise (n + 1)) (𝓝[≠] 0) (𝓝 0) by
      simpa [show rise (n + 1) 0 = 0 by simp [rise]] using
        (hc.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto)
  · have hh : rise (n+1) x = x ^ (n + 1) := by simp [rise, max_eq_left hx.le]
    have h := (hasDerivAt_id' x).pow (n+2)
    rw [mul_one, show n+2-1 = n+1 by omega] at h
    rw [hh]
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [rise, max_eq_left (le_of_lt hy)]

private theorem rise_diff (n : ℕ) : Differentiable ℝ (rise (n+2)) :=
  fun x => (rise_deriv n x).differentiableAt

theorem rise_formula (n : ℕ) :
    deriv (rise (n+2)) = fun x => (↑(n+2 : ℕ) : ℝ) * rise (n+1) x :=
  funext fun x => (rise_deriv n x).deriv

theorem rise_smooth (hn : 3 ≤ n) : ContDiff ℝ 2 (rise n) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h₁ : ContDiff ℝ 1 (rise (m+2)) := by
    refine (contDiff_succ_iff_deriv (n := 0)).mpr ⟨rise_diff m, by simp, ?_⟩
    rw [rise_formula, contDiff_zero]
    exact continuous_const.mul ((continuous_id.max continuous_const).pow _)
  have h₂ : ContDiff ℝ 2 (rise (m+3)) := by
    refine (contDiff_succ_iff_deriv (n := 1)).mpr ⟨rise_diff (m+1), by simp, ?_⟩
    rw [rise_formula (m+1)]
    exact contDiff_const.mul h₁
  exact h₂

theorem window_smooth (C H : ℝ) (hn : 3 ≤ n) : ContDiff ℝ 2 (window C H n) :=
  (rise_smooth hn).comp (contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2))

theorem edge_smooth (U σ : ℝ) (k : ℕ) : ContDiff ℝ 2 (edge U σ k) :=
  (contDiff_const.add (contDiff_const.mul contDiff_id)).pow k

private theorem window_diff (hn : 2 ≤ n) (C H y : ℝ) :
    HasDerivAt (window C H n) (↑n * window C H (n-1) y * (-(2 * (y-C)))) y := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h := (((hasDerivAt_id' y).sub_const C).pow 2).const_sub (H ^ 2)
  norm_num at h
  exact (rise_deriv m _).comp y h

private theorem edge_diff (k : ℕ) (U σ x : ℝ) :
    HasDerivAt (edge U σ k) (↑k * edge U σ (k-1) x * σ) x := by
  have h := ((hasDerivAt_id' x).const_mul σ).const_add U
  rw [mul_one] at h
  exact h.pow k

theorem window_jet (hn : 3 ≤ n) (C H y : ℝ) :
    deriv (window C H n) y = -2 * n * (y - C) * window C H (n-1) y ∧
    deriv (deriv (window C H n)) y = 4 * n * (n - 1 : ℝ) * (y - C) ^ 2 * window C H (n-2) y -
      2 * n * window C H (n-1) y := by
  have h (t : ℝ) := (window_diff (n := n) (by omega) C H t).deriv
  refine ⟨by rw [h]; ring, ?_⟩
  have he := ((window_diff (n := n - 1) (by omega) C H y).const_mul (n : ℝ)).mul
    (((hasDerivAt_id' y).sub_const C).const_mul 2).neg
  rw [funext h]
  refine he.deriv.trans ?_
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, show n-1-1 = n-2 by omega, Pi.neg_apply]
  ring

theorem edge_jet (hk : 2 ≤ k) (U σ x : ℝ) :
    deriv (edge U σ k) x = ↑k * edge U σ (k-1) x * σ ∧
    deriv (deriv (edge U σ k)) x =
      ↑k * (k - 1 : ℝ) * edge U σ (k-2) x * σ ^ 2 := by
  have h (t : ℝ) := (edge_diff k U σ t).deriv
  have he := (((edge_diff (k-1) U σ x).const_mul (k : ℝ)).mul_const σ).deriv
  refine ⟨h x, ?_⟩
  rw [funext h]
  refine he.trans ?_
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, show k-1-1 = k-2 by omega]
  ring

end Fusion.Transport
