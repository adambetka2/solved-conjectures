module

public import CoverEntropy.HeatTransfer

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CoverEntropy

open Finset Filter Topology Real

variable {d : ℕ}

theorem negative_rate (hd : 3 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
      (1+ε) * (radialMoment d a - 1) - speed d * log a < 0 := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have h1 : (0 : ℝ) < d - (1 : ℝ) := by linarith
  have h2 : (0 : ℝ) < d - (2 : ℝ) := by linarith
  have he : 0 < 1+ε := by linarith
  have hlt : (1 + ((d : ℝ) - 2) / (1 + ε)) / (d - 1) < 1 := by
    rw [div_lt_iff₀ h1]
    have h := div_lt_self h2 (by linarith : 1 < 1 + ε)
    linarith
  obtain ⟨a,hal,ha1⟩ := exists_between hlt
  have ha : 0 < a := lt_trans (div_pos (by positivity) h1) hal
  refine ⟨a,ha,ha1.le,?_⟩
  have hneg : (d : ℝ) - 2 - (1+ε) * ((d - 1) * a - 1) < 0 := by
    have hu := (div_lt_iff₀ h1).mp hal
    have hv := (div_lt_iff₀ he).mp (show ((d : ℝ)-2)/(1+ε) < (d - 1) * a - 1 by linarith)
    linarith
  have hv : 0 ≤ speed d := (div_pos h2 hd0).le
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [log_inv] at hl
  calc
    _ ≤ (1+ε) * (radialMoment d a - 1) + speed d * (a⁻¹ - 1) := by
      linarith [mul_le_mul_of_nonneg_left hl hv]
    _ = (1-a) / (a * d) * ((d : ℝ) - 2 - (1+ε) * ((d - 1) * a - 1)) := by
      unfold radialMoment speed
      field_simp
      ring
    _ < 0 := mul_neg_of_pos_of_neg (div_pos (by linarith) (mul_pos ha hd0)) hneg

theorem entropy_limit (hd : 3 ≤ d) (G : ℕ → Cover d) (s : ℕ → ℝ)
    (hg : Tendsto (fun n => (G n).up.size) atTop atTop)
    (h : Tendsto (fun n => deficit (G n).proj ((G n).up.endpoint (lengthAt (G n) (s n))) /
      Real.log (G n).up.size) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => deficit (G n).proj
      ((G n).up.kernel.heatKernel ((1+ε) * location (G n) (s n))) / Real.log (G n).up.size)
      atTop (𝓝 0) := by
  let L (n : ℕ) := Real.log (G n).up.size
  let T (n : ℕ) := location (G n) (s n)
  let r (n : ℕ) := lengthAt (G n) (s n)
  have hl : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hg)
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hv : 0 < speed d := div_pos (by linarith) (by linarith)
  have hm : 0 < Real.log ((d : ℝ) - 1) * speed d := mul_pos (Real.log_pos (by linarith)) hv
  have ht : Tendsto T atTop atTop := by
    refine tendsto_atTop_mono' atTop (Eventually.of_forall fun n => ?_)
      (hl.atTop_mul_const (inv_pos.mpr hm))
    rw [← div_eq_mul_inv]
    exact le_max_left _ _
  obtain ⟨a,ha,ha1,hneg⟩ := negative_rate hd hε
  let c := (1+ε) * (radialMoment d a - 1) - speed d * log a
  have hc : Tendsto (fun n => Real.exp (T n * c) / a) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (ht.atTop_mul_const_of_neg hneg)).div_const a
  have hu := (h.add (hl.const_div_atTop (Real.log (Walk.factor d)))).add hc
  rw [zero_add,zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hl.eventually (eventually_gt_atTop 0),ht.eventually (eventually_gt_atTop 0)]
      with n hL hT
    have ht' : 0 < (1+ε) * T n := by positivity
    exact div_nonneg (div_nonneg (sum_nonneg (fun x _ => kl_nonneg _
      ((G n).up.kernel.heatKernel_nonneg ht'.le x))) (by positivity)) hL.le
  filter_upwards [hl.eventually (eventually_gt_atTop 0),ht.eventually (eventually_gt_atTop 0)]
    with n hL hT
  have ht' : 0 < (1+ε) * T n := by positivity
  apply (div_le_div_of_nonneg_right (heat_transfer d hd (G n) (r n) _ a ht' ha ha1) hL.le).trans
  rw [add_div,add_div]
  refine add_le_add_right ?_ _
  change L n / a ^ r n * Real.exp ((1+ε) * T n * (radialMoment d a - 1)) / L n ≤
    Real.exp (T n * c) / a
  have hb : (r n : ℝ) ≤ speed d * T n + 1 := (Nat.ceil_lt_add_one (mul_pos hv hT).le).le
  calc
    _ = Real.exp ((1+ε) * T n * (radialMoment d a - 1) - r n * log a) := by
      rw [Real.exp_sub,Real.exp_natCast_mul,Real.exp_log ha]
      field_simp
    _ ≤ Real.exp (T n * c - log a) := by
      apply Real.exp_le_exp.mpr
      unfold c
      linarith [mul_le_mul_of_nonpos_right hb (Real.log_nonpos ha.le ha1)]
    _ = _ := by rw [Real.exp_sub,Real.exp_log ha]

end CoverEntropy
end
