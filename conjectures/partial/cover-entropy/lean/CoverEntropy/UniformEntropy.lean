module

public import CoverEntropy.CoverLower

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy

open Finset ExpanderCutoff
open Real (log log_inv log_mul log_le_log)

variable {d : ℕ}

variable {V W : Type} [Fintype V] [Nonempty V] [DecidableEq W]

theorem relative_uniform (π : V → W) {p : V → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) :
    kl p (liftLaw π p) ≤ ∑ i, p i * log (Fintype.card V * p i) := by
  let N := (Fintype.card V : ℝ)
  have hn : 0 < N := by unfold N; positivity
  have hh (i : V) : p i * log (p i / liftLaw π p i) ≤
      p i * log (N * p i) + (p i / liftLaw π p i) / N - p i := by
    rcases (hp i).eq_or_lt with h|h
    · simp [← h]
    have hl := lift_pos π hp h
    have hu := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hn hl))
    rw [log_inv,log_mul hn.ne' hl.ne'] at hu
    have hv := mul_le_mul_of_nonneg_left hu h.le
    rw [mul_sub,show p i * (N * liftLaw π p i)⁻¹ = (p i / liftLaw π p i) / N
      by field_simp,mul_one] at hv
    rw [Real.log_div h.ne' hl.ne',Real.log_mul hn.ne' h.ne']
    linarith
  have hb := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [sum_sub_distrib,sum_add_distrib,← sum_div,hs] at hb
  have he := (div_le_iff₀ hn).mpr (show ∑ i, p i / liftLaw π p i ≤ 1 * N by
    rw [one_mul]; exact ratio_sum π p)
  unfold kl
  change _ ≤ ∑ i, p i * log (N * p i)
  linarith

theorem relative_bound (π : V → W) {p : V → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) :
    kl p (liftLaw π p) ≤ log (Fintype.card V) := by
  apply (relative_uniform π hp hs).trans
  apply le_trans _ (show ∑ i, p i * log (Fintype.card V) ≤ log (Fintype.card V) by
    rw [← sum_mul,hs,one_mul])
  refine sum_le_sum fun i _ => ?_
  rcases (hp i).eq_or_lt with h|h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
    (mul_le_of_le_one_right (by positivity) ((single_le_sum (fun j _ => hp j)
      (mem_univ i)).trans_eq hs))) h.le

theorem mean_bound (π : V → W) {B : V → V → ℝ} {a : ℝ}
    (h : ∀ x, kl (B x) (liftLaw π (B x)) ≤ a) : deficit π B ≤ a := by
  have hn : (0 : ℝ) < Fintype.card V := by positivity
  rw [deficit,div_le_iff₀ hn,mul_comm]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) (fun x _ => h x)

end CoverEntropy
end
