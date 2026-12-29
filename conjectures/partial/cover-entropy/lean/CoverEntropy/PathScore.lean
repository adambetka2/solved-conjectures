module

public import CoverEntropy.LogWindow

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy

open Finset Filter Topology Real ExpanderCutoff

variable {d : ℕ}

def scoreAt (N w : ℝ) : ℝ := min (log N) (max 0 (log (N*w)))

theorem score_estimate {N w : ℝ} (hN : 1 ≤ N) (hw : 0 ≤ w) :
    0 ≤ scoreAt N w ∧ scoreAt N w ≤ log N ∧ scoreAt N w ≤ N*w := by
  refine ⟨le_min (log_nonneg hN) (le_max_left _ _),min_le_left _ _,
    (min_le_right _ _).trans (max_le (by positivity) ?_)⟩
  rcases hw.eq_or_lt with h|h
  · simp [← h]
  linarith [log_le_sub_one_of_pos (show 0 < N*w by positivity)]

theorem score_path {N w p D : ℝ} (hN : 0 < N) (hp : 0 < p) (hu : p ≤ 1) (hd : 1 ≤ D)
    (h : p ≤ D*w) : log (N*p) ≤ scoreAt N w + log D := by
  have hd0 := zero_lt_one.trans_le hd
  have hw := pos_of_mul_pos_right (hp.trans_le h) hd0.le
  rw [scoreAt,← min_add_add_right]
  refine le_min ((log_le_log (by positivity) (mul_le_of_le_one_right hN.le hu)).trans
    (le_add_of_nonneg_right (log_nonneg hd))) ?_
  have h1 := log_le_log (mul_pos hN hp) (mul_le_mul_of_nonneg_left h hN.le)
  rw [show N*(D*w) = N*w*D by ring,Real.log_mul (mul_pos hN hw).ne' hd0.ne'] at h1
  exact h1.trans (add_le_add_left (le_max_right _ _) _)

namespace Walk

variable (G : Walk d) (hd : 3 ≤ d)

def spread (p : Fin G.size → ℝ) (m : ℕ) (y : Fin G.size) :=
  ∑ s ∈ range (m+1), ∑ z, p z * G.endpoint s z y

include hd
variable {p : Fin G.size → ℝ}

theorem spread_sum (hs : ∑ i, p i = 1) (m : ℕ) :
    ∑ y, G.spread p m y = (m : ℝ)+1 := by
  unfold spread
  rw [sum_comm]
  have hh (s) : ∑ y, ∑ z, p z * G.endpoint s z y = 1 := by
    rw [sum_comm]
    simp only [← mul_sum,G.endpoint_sum hd,mul_one,hs]
  simp [hh]

theorem spread_nonneg (hp : ∀ i, 0 ≤ p i) (m : ℕ) (y : Fin G.size) :
    0 ≤ G.spread p m y :=
  sum_nonneg fun _ _ => sum_nonneg fun z _ => mul_nonneg (hp z) (G.endpoint_nonneg hd _ _ _)

theorem spread_path (hp : ∀ i, 0 ≤ p i) {s m : ℕ} (hsm : s ≤ m)
    {z y : Fin G.size} (h : 0 < G.endpoint s z y) :
    p z ≤ (d * ((d : ℝ)-1)^m) * G.spread p m y := by
  have hq : 1 ≤ (d : ℝ)-1 := by linarith [branching hd]
  have hh := (G.endpoint_mass hd s h).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq hsm) (Nat.cast_nonneg _)) h.le)
  have he (k i) := mul_nonneg (hp i) (G.endpoint_nonneg hd k i y)
  have hz : p z * G.endpoint s z y ≤ G.spread p m y :=
    (single_le_sum (fun i _ => he s i) (mem_univ z)).trans (single_le_sum
      (fun k _ => sum_nonneg (fun i _ => he k i)) (mem_range.mpr (Nat.lt_succ_of_le hsm)))
  apply le_trans _ (mul_le_mul_of_nonneg_left hz
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hq) _)))
  linarith [mul_le_mul_of_nonneg_left hh (hp z)]

end Walk

end CoverEntropy
end
