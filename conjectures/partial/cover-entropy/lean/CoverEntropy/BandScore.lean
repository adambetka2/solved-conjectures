module

public import CoverEntropy.PathScore

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy

open Finset Filter Topology Real ExpanderCutoff

variable {d : ℕ}

def cost (d m : ℕ) := log (d : ℝ) + m * log ((d : ℝ)-1)

theorem cost_nonneg (hd : 3 ≤ d) (m : ℕ) : 0 ≤ cost d m := by
  have hh := branching hd
  exact add_nonneg (log_nonneg (by linarith))
    (mul_nonneg (by positivity) (log_nonneg (by linarith)))

namespace Cover

variable (G : Cover d) (hd : 3 ≤ d)

def witness (r m : ℕ) (x y : Fin G.up.size) :=
  scoreAt G.up.size (G.up.spread (G.up.endpoint r x) m y)

include hd

theorem witness_sum (r m : ℕ) (x : Fin G.up.size) :
    ∑ y, 1 / (G.up.size : ℝ) * G.witness r m x y ≤ (m : ℝ)+1 := by
  have hN : 1 ≤ (G.up.size : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt x.isLt)
  have he (y) := (score_estimate hN
    (G.up.spread_nonneg hd (G.up.endpoint_nonneg hd r x) m y)).2.2
  rw [← mul_sum,one_div,← div_eq_inv_mul,div_le_iff₀ (zero_lt_one.trans_le hN)]
  apply (sum_le_sum (s := univ) (fun y _ => he y)).trans
  rw [← mul_sum,G.up.spread_sum hd (G.up.endpoint_sum hd r x),mul_comm]

theorem band_score (r m s : ℕ) (hs : s ≤ m) (x : Fin G.up.size) :
    kl (G.up.endpoint r x) (liftLaw G.proj (G.up.endpoint r x)) ≤
      (∑ y, G.up.endpoint (r+s) x y * G.witness r m x y) + cost d m := by
  let p := G.up.endpoint r x
  let q := G.up.endpoint (r+s) x
  let N := (G.up.size : ℝ)
  let f := G.witness r m x
  have : Nonempty (Fin G.up.size) := ⟨x⟩
  have hN : 0 < N := by unfold N; exact_mod_cast (Nat.zero_lt_of_lt x.isLt)
  have hp := G.up.endpoint_nonneg hd r x
  have h1 := G.up.endpoint_sum hd r x
  apply (relative_uniform G.proj hp h1).trans
  rw [Fintype.card_fin]
  obtain ⟨A,ha,hr,hc,hb⟩ := G.up.coupled hd r s x
  have hD : 1 ≤ (d : ℝ)*((d : ℝ)-1)^m := by
    have hh := branching hd
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  have he (z y) : A z y * log (N * p z) ≤ A z y * (f y + cost d m) := by
    rcases (ha z y).eq_or_lt with h|h
    · simp [← h]
    have hu := h.trans_le (hb z y)
    have hpos := pos_of_mul_pos_right hu
      (mul_nonneg (zero_le_one.trans (Walk.factor_one hd)) (hp z))
    have hz := pos_of_mul_pos_right (pos_of_mul_pos_left hu hpos.le)
      (zero_le_one.trans (Walk.factor_one hd))
    have hw := score_path hN hz ((single_le_sum (fun i _ => hp i) (mem_univ z)).trans_eq h1)
      hD (G.up.spread_path hd hp hs hpos)
    have hq : 0 < (d : ℝ)-1 := by linarith [branching hd]
    rw [log_mul (by linarith : (d : ℝ) ≠ 0) (pow_pos hq m).ne',log_pow] at hw
    exact mul_le_mul_of_nonneg_left hw h.le
  calc
    _ = ∑ z, ∑ y, A z y * log (N*p z) := by simp only [← sum_mul,hr]; rfl
    _ ≤ ∑ z, ∑ y, A z y * (f y + cost d m) :=
      sum_le_sum fun z _ => sum_le_sum fun y _ => he z y
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_mul,hc,mul_add,sum_add_distrib,G.up.endpoint_sum hd,one_mul]
      rfl

end Cover

end CoverEntropy
end
