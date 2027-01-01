module

public import CoverEntropy.RadialMoment

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy

open Finset ExpanderCutoff

variable {d : ℕ}

theorem Cover.heat_from (G : Cover d) (hd : 3 ≤ d) (r : ℕ)
    {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (ha1 : a ≤ 1) (x : Fin G.up.size) :
    kl (G.up.kernel.heatKernel t x) (liftLaw G.proj (G.up.kernel.heatKernel t x)) ≤
      kl (G.up.endpoint r x) (liftLaw G.proj (G.up.endpoint r x)) + Real.log (Walk.factor d) +
        Real.log G.up.size / a ^ r * Real.exp (t * (radialMoment d a - 1)) := by
  let q := G.up.kernel.heatKernel t x
  let f (y) := Real.log (q y / liftLaw G.proj q y)
  let b := kl (G.up.endpoint r x) (liftLaw G.proj (G.up.endpoint r x)) + Real.log (Walk.factor d)
  let L := Real.log G.up.size
  have hn : 1 ≤ (G.up.size : ℝ) := by exact_mod_cast (show 1 ≤ G.up.size from Nat.succ_le_of_lt
    (Nat.zero_lt_of_lt x.isLt))
  have hl : 0 ≤ L := Real.log_nonneg hn
  have hb : 0 ≤ b := add_nonneg (kl_nonneg _ (G.up.endpoint_nonneg hd _ _))
    (Real.log_nonneg (Walk.factor_one hd))
  have hq : ∀ y, 0 < q y := G.up.heat_pos hd ht x
  have hf (y) : f y ≤ L := by
    have hu (z) := div_pos (hq z) (lift_pos G.proj (fun i => (hq i).le) (hq z))
    apply Real.log_le_log (hu y)
    have h := (single_le_sum (fun i _ => (hu i).le) (mem_univ y)).trans (ratio_sum G.proj q)
    simpa using h
  refine G.up.heat_score hd f x (b := b) ht.le ha ha1 (div_nonneg hl (pow_pos ha r).le) ?_
  intro n
  rcases le_total r n with h|h
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
    exact (relative_test G.proj (G.up.endpoint_nonneg hd _ x) hq).trans
      ((G.propagate_from hd r s x).trans (le_add_of_nonneg_right (by positivity)))
  · calc
      _ ≤ ∑ y, G.up.endpoint n x y * L :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hf y) (G.up.endpoint_nonneg hd _ _ _)
      _ = L := by rw [← sum_mul, G.up.endpoint_sum hd, one_mul]
      _ ≤ L / a ^ r * a ^ n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha r)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha.le ha1 h) hl
      _ ≤ _ := le_add_of_nonneg_left hb

theorem heat_transfer : HeatTransfer := by
  intro d hd G r t a ht ha ha1
  have : Nonempty (Fin G.up.size) := G.up.connected.nonempty
  have hn : (0 : ℝ) < Fintype.card (Fin G.up.size) := by positivity
  have h := sum_le_sum (s := univ) (fun x _ => G.heat_from hd r ht ha ha1 x)
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_univ,
    nsmul_eq_mul, nsmul_eq_mul] at h
  have hh := div_le_div_of_nonneg_right h hn.le
  rw [add_div, add_div, mul_div_cancel_left₀ _ hn.ne', mul_div_cancel_left₀ _ hn.ne'] at hh
  exact hh

theorem heat_collision (G : Cover d) (hd : 3 ≤ d) (r : ℕ)
    {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (ha1 : a ≤ 1) :
    deficit G.proj (G.up.kernel.heatKernel t) ≤
      2 * Real.log (1 + residual G.proj (G.up.endpoint r)) + Real.log (Walk.factor d) +
        Real.log G.up.size / a ^ r * Real.exp (t * (radialMoment d a - 1)) := by
  have : Nonempty (Fin G.up.size) := G.up.connected.nonempty
  exact (heat_transfer d hd G r t a ht ha ha1).trans (add_le_add_left (add_le_add_left
    (collision_bound G.proj _ (G.up.endpoint_nonneg hd r) (G.up.endpoint_sum hd r)) _) _)

end CoverEntropy
end
