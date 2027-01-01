module

public import Fusion.Transport.Window

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Band

variable {a χ V U W H σ r h v u x y : ℝ} {k n : ℕ}

private theorem velocity_bound (hw : |x| ≤ U) (hr : 0 ≤ r) (hr' : r ≤ 1) (hh : |h| ≤ χ)
    (hv : |v| ≤ V) : |(r + h) * x + v| ≤ velocity χ V U := by
  have ht := (abs_nonneg h).trans hh
  have hc : |r + h| ≤ 1 + χ :=
    (abs_add_le _ _).trans (add_le_add (by simpa only [abs_of_nonneg hr] using hr') hh)
  refine (abs_add_le _ _).trans (add_le_add ?_ hv)
  rw [abs_mul]
  exact mul_le_mul hc hw (abs_nonneg _) (by positivity)

private theorem projected_floor {B C T : ℝ} (hx : |x| ≤ U)
    (hr : r ≤ 1) (hb : |B| ≤ velocity χ V U) (hs : |σ| = 1)
    (hT : 0 ≤ T) (ht : T ≤ 2 * U) (hk : 0 ≤ C) :
    C * ((C - 1) * a ^ 2 - U ^ 2 - 2 * U * velocity χ V U) ≤
      C * ((C - 1) * a ^ 2 - r * x ^ 2 + σ * B * T) := by
  have hsq : r * x ^ 2 ≤ U ^ 2 :=
    (mul_le_of_le_one_left (sq_nonneg _) hr).trans (sq_le_sq.mpr (hx.trans (le_abs_self _)))
  have he : |σ * B * T| ≤ velocity χ V U * (2 * U) := by
    rw [abs_mul, abs_mul, hs, one_mul, abs_of_nonneg hT]
    exact mul_le_mul hb ht hT ((abs_nonneg _).trans hb)
  apply mul_le_mul_of_nonneg_left _ hk
  linarith [(abs_le.mp he).1]

private theorem residual {p q d J T D n c : ℝ} (hH : 0 < H) (hJ : J = H ^ 2 - D ^ 2)
    (hj : 0 ≤ J) (hn : 0 ≤ n) (hc : 0 ≤ c)
    (hp : 2 * n * c * T ^ 2 ≤ H ^ 2 * p) (hq : 2 * n * c ≤ q) (hd : d ≤ c) :
    0 ≤ p * J ^ 2 + q * D ^ 2 * T ^ 2 - 2 * n * d * J * T ^ 2 := by
  have ht : H ^ 2 * (J - D ^ 2) ≤ J ^ 2 := by
    rw [hJ]
    nlinarith only [sq_nonneg (D ^ 2)]
  have he := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * n * c * T ^ 2 by positivity)
  have he' := mul_le_mul_of_nonneg_right hp (sq_nonneg J)
  have hf : 2 * n * c * T ^ 2 * (J - D ^ 2) ≤ p * J ^ 2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < H ^ 2 by positivity)).mp
    linarith only [he, he']
  have hu := mul_le_mul_of_nonneg_right hq (show 0 ≤ D ^ 2 * T ^ 2 by positivity)
  have hv := mul_le_mul_of_nonneg_right hd (show 0 ≤ 2 * n * J * T ^ 2 by positivity)
  linarith only [hf, hu, hv]

private theorem field_residual (hh : 0 < H) (hx : |x| ≤ U) (hy : |y| ≤ W)
    (hr' : r ≤ 1) (hv : |v| ≤ velocity χ V U) (hu : |u| ≤ velocity χ V W)
    (hs : |σ| = 1) (hk : admissible a χ V U W H k n)
    {T J D : ℝ} (hT : 0 ≤ T) (ht : T ≤ 2 * U) (hJ : J = H ^ 2 - D ^ 2) (hj : 0 ≤ J) :
    0 ≤ k * ((k - 1 : ℝ) * a ^ 2 - r * x ^ 2 + σ * v * T) * J ^ 2 +
      (4 * n * ((n - 1 : ℝ) * a ^ 2 - r * y ^ 2)) * D ^ 2 * T ^ 2 -
      2 * n * (a ^ 2 + r * y ^ 2 + u * D) * J * T ^ 2 := by
  have hw := (abs_nonneg _).trans hy
  have hz := (abs_nonneg _).trans hu
  have hc : 0 ≤ edgeCost a χ V W H := by unfold edgeCost; positivity
  have hysq : r * y ^ 2 ≤ W ^ 2 :=
    (mul_le_of_le_one_left (sq_nonneg _) hr').trans (sq_le_sq.mpr (hy.trans (le_abs_self _)))
  apply residual (c := edgeCost a χ V W H) hh hJ hj (by positivity) hc
  · have hb := projected_floor (a := a) hx hr' hv hs hT ht
      (Nat.cast_nonneg (α := ℝ) k)
    have hts : T ^ 2 ≤ (2 * U) ^ 2 := pow_le_pow_left₀ hT ht 2
    have hm := mul_le_mul_of_nonneg_left hts (show 0 ≤ 2 * (n : ℝ) * edgeCost a χ V W H by positivity)
    linarith only [hm, hk.2.2.2, mul_le_mul_of_nonneg_left hb (sq_nonneg H)]
  · have hb : edgeCost a χ V W H / 2 ≤ (n - 1 : ℝ) * a ^ 2 - r * y ^ 2 := by
      linarith only [hysq, hk.2.2.1]
    linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) n)]
  · have hd : |D| ≤ H := by
      have h := sq_le_sq.mp (show D ^ 2 ≤ H ^ 2 by linarith)
      rwa [abs_of_pos hh] at h
    have hmul := mul_le_mul hu hd (abs_nonneg _) hz
    rw [← abs_mul] at hmul
    unfold edgeCost
    linarith [le_abs_self (u * D)]

set_option maxHeartbeats 600000 in
private theorem factor (T J D v u x y r a k n A B : ℝ) (hs : σ = 1 ∨ σ = -1) :
    ((a ^ 2 + r * x ^ 2) * (k * (k - 1) * A * σ ^ 2) + v * (k * (A * T) * σ)) *
        (B * J ^ 2) +
      (A * T ^ 2) * ((a ^ 2 + r * y ^ 2) *
        (4 * n * (n - 1) * D ^ 2 * B - 2 * n * (B * J)) + u * (-2 * n * D * (B * J))) -
      2 * r * x * y * (k * (A * T) * σ) * (-2 * n * D * (B * J)) =
    A * B * (r * (k * σ * x * J + 2 * n * y * D * T) ^ 2 +
      (k * ((k - 1) * a ^ 2 - r * x ^ 2 + σ * v * T) * J ^ 2 +
      (4 * n * ((n - 1) * a ^ 2 - r * y ^ 2)) * D ^ 2 * T ^ 2 -
      2 * n * (a ^ 2 + r * y ^ 2 + u * D) * J * T ^ 2)) := by
  rcases hs with rfl | rfl <;> ring

private theorem powers (hk : 2 ≤ k) (t : ℝ) :
    t ^ k = t ^ (k-2) * t ^ 2 ∧ t ^ (k-1) = t ^ (k-2) * t :=
  ⟨by rw [← pow_add, Nat.sub_add_cancel hk], by rw [← pow_succ, show k-2+1 = k-1 by omega]⟩

theorem band_floor {C : ℝ} (hh : 0 < H) (hx : |x| ≤ U) (hy : |y| ≤ W)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hh' : |h| ≤ χ) (hv : |v| ≤ V) (hu : |u| ≤ V)
    (hs : σ = 1 ∨ σ = -1) (hk : admissible a χ V U W H k n) :
    0 ≤ projected a r h v x (edge U σ k) * window C H n y +
      edge U σ k x * projected a r (-h) u y (window C H n) -
      2 * r * x * y * deriv (edge U σ k) x * deriv (window C H n) y := by
  have ⟨he, he'⟩ := edge_jet hk.1 U σ x
  have ⟨hw, hw'⟩ := window_jet hk.2.1 C H y
  have ⟨h₁,h₂⟩ := powers hk.1 (U + σ * x)
  have ⟨h₃,h₄⟩ := powers (le_trans (by decide : 2 ≤ 3) hk.2.1) (max (H ^ 2 - (y-C)^2) 0)
  rw [projected, projected, he', he, hw', hw]
  unfold edge window
  rw [h₁, h₂, h₃, h₄, factor _ _ _ _ _ _ _ _ _ _ _ _ _ hs]
  have hs' : |σ| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have ha : |σ * x| ≤ U := by rwa [abs_mul, hs', one_mul]
  have hT : 0 ≤ U + σ * x := by linarith [(abs_le.mp ha).1]
  have ht : U + σ * x ≤ 2 * U := by linarith [(abs_le.mp ha).2]
  rcases le_total (H ^ 2 - (y - C) ^ 2) 0 with hz | hz
  · have hn := hk.2.1
    rw [max_eq_right hz, zero_pow (show n-2 ≠ 0 by omega), mul_zero, zero_mul]
  · rw [max_eq_left hz]
    refine mul_nonneg (by positivity) (add_nonneg (mul_nonneg hr (sq_nonneg _)) ?_)
    exact field_residual hh hx hy hr' (velocity_bound hx hr hr' hh' hv)
      (velocity_bound hy hr hr' (by rwa [abs_neg]) hu) hs' hk hT ht rfl hz

end Band

end Fusion.Transport
