module

public import CoverEntropy.EndpointMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy

open Finset Filter Topology Real ExpanderCutoff

variable {d : ℕ}

theorem ball_sum (hd : 3 ≤ d) (k : ℕ) :
    ∑ n ∈ range k, ((d : ℝ)-1)^n ≤ ((d : ℝ)-1)^k := by
  have hh := branching hd
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,pow_succ]
    linarith [mul_le_mul_of_nonneg_left hh (pow_nonneg (by linarith : 0 ≤ (d : ℝ)-1) k)]

theorem Walk.tree_ball (G : Walk d) (hd : 3 ≤ d) {t v : ℝ} (ht : 0 ≤ t)
    (A : Envelope d t) (ha : ∀ n, 0 ≤ A.level 0 n)
    (hb : ∀ n : ℕ, v*t ≤ n → 1 ≤ A.level 0 n) (x : Fin G.size) :
    1 - A.price - d * ((d : ℝ)-1)^⌈v*t⌉₊ / G.size ≤ G.distance t x := by
  let k := ⌈v*t⌉₊
  let q := (d : ℝ)-1
  have hq : 0 ≤ q := by unfold q; linarith [branching hd]
  let w (n : ℕ) (y) := (d : ℝ)*q^n*G.endpoint n x y
  let f y := min 1 (∑ n ∈ range k, w n y)
  have hw (n y) : 0 ≤ w n y := mul_nonneg (by positivity) (G.endpoint_nonneg hd _ _ _)
  have hf (y) : 0 ≤ f y := le_min zero_le_one (sum_nonneg fun n _ => hw n y)
  have hu (y) : f y ≤ 1 := min_le_left _ _
  have hs : ∑ y, f y ≤ (d : ℝ)*q^k := by
    refine le_trans (sum_le_sum (s := univ) (fun y _ => min_le_right 1 (∑ n ∈ range k, w n y))) ?_
    rw [sum_comm]
    simp only [w,← mul_sum,G.endpoint_sum hd,mul_one]
    exact mul_le_mul_of_nonneg_left (ball_sum hd k) (by positivity)
  have hp := G.envelope hd ht A (fun y => 1-f y) x (by
    intro n
    by_cases hn : n < k
    · refine le_trans (sum_nonpos fun y _ => ?_) (ha n)
      by_cases hy : 0 < G.endpoint n x y
      · have hh : 1 ≤ f y := le_min le_rfl ((G.endpoint_mass hd n hy).trans
          (single_le_sum (f := fun m => w m y) (fun m _ => hw m y) (mem_range.mpr hn)))
        exact mul_nonpos_of_nonneg_of_nonpos hy.le (sub_nonpos.mpr hh)
      rw [le_antisymm (not_lt.mp hy) (G.endpoint_nonneg hd _ _ _),zero_mul]
    · apply le_trans _ (hb n ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_of_not_gt hn))))
      apply le_trans _ (G.endpoint_sum hd n x).le
      exact sum_le_sum fun y _ => mul_le_of_le_one_right (G.endpoint_nonneg hd _ _ _)
        (sub_le_self _ (hf y)))
  simp only [mul_sub,mul_one,sum_sub_distrib,G.kernel.heatKernel_row_sum] at hp
  have hh := test_tv f _ _ (G.kernel.heatKernel_row_sum t x) G.uniform_sum hf hu
  rw [← mul_sum,one_div,← div_eq_inv_mul] at hh
  unfold distance
  simp only [one_div]
  linarith [div_le_div_of_nonneg_right hs (by positivity : 0 ≤ (G.size : ℝ))]

end CoverEntropy
end
