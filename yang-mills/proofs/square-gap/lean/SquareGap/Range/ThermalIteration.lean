module

public import SquareGap.Range.ThermalScale

@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Gromov.Quantum.Thermal YMMassGap YMMassGap.VolumeGap YMMassGap.ThermalBridge
open Results.YMCubeDoubling

namespace Results.YMSquareBound.Range
namespace Thermal

variable {Z : Table} (H : Tori Z) {t₀ t : ℕ}

lemma raise_time (ht₀ : 3 ≤ t₀) (ht : t₀ ≤ t) (hs : BoundAt H t₀ t) :
    ∃ u : ℕ, t < u ∧ 3 * u ≤ 4 * t ∧ BoundAt H t₀ u := by
  let u := (6 * t + 4) / 5
  have p : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have l : 6 * (t : ℝ) ≤ 5 * u := by exact_mod_cast (show 6 * t ≤ 5 * u by omega)
  have e : 3 * u ≤ 4 * t := by
    by_cases h : 6 ≤ t
    · omega
    have h3 := ht₀.trans ht
    unfold u
    interval_cases t <;> decide
  have r : 3 * (u : ℝ) ≤ 4 * t := by exact_mod_cast e
  refine ⟨u, by omega, e, grow_bound H ht₀ ht (by omega) (d := u / (t : ℝ)) ?_ ?_ (div_mul_cancel₀ _ p.ne').symm hs⟩
  · rw [le_div_iff₀ p]; linarith
  · rw [div_le_iff₀ p]; linarith

lemma large_scale {t : ℕ} (ht₀ : 3 ≤ t₀) (ht : t₀ ≤ t) (hl : t ≤ 640 * t₀) (hs : BoundAt H t₀ t) :
    ∃ u : ℕ, 480 * t₀ ≤ u ∧ u ≤ 640 * t₀ ∧ BoundAt H t₀ u := by
  by_cases h : 480 * t₀ ≤ t
  · exact ⟨t, h, hl, hs⟩
  obtain ⟨v, e, bound, step⟩ := raise_time H ht₀ ht hs
  exact large_scale ht₀ (show t₀ ≤ v by omega) (by omega) step
termination_by 480 * t₀ - t
decreasing_by omega

lemma end_rate (ht₀ : 3 ≤ t₀) (ht : 480 * t₀ ≤ t) :
    budget * exp (decay t₀ t) ≤ 1 / 54000 := by
  have p : 0 < (t₀ : ℝ) := by exact_mod_cast (show 0 < t₀ by omega)
  have q : (480 : ℝ) ≤ t / (t₀ : ℝ) := (le_div_iff₀ p).mpr (by exact_mod_cast ht)
  have d : decay t₀ t ≤ -(7 + 1 / 6) := by unfold decay; linarith
  have a : (27 / 10 : ℝ) ^ 7 ≤ exp 7 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27 / 10)
      (by linarith only [Real.exp_one_gt_d9] : (27 : ℝ) / 10 ≤ exp 1) 7
    rw [← exp_natCast_mul] at this
    norm_num at this
    norm_num
    exact this
  have b := mul_le_mul a (add_one_le_exp (1 / 6)) (by norm_num) (exp_pos _).le
  rw [← exp_add] at b
  refine (mul_le_mul_of_nonneg_left (exp_monotone d) budget_pos.le).trans ?_
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  unfold budget
  linarith only [b]

lemma triple_side {X : ℕ → ℕ → ℝ} (h : Slice X) (ht : 3 ≤ t) : X (3 * t) t ≤ 3 * X (2 * t) t := by
  have r := h.grow ht (p := 2 * t) (a := 3 * t) (by omega) (by omega)
  push_cast at r
  have p : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  apply le_of_mul_le_mul_left _ p
  linarith only [r]

lemma to_defect (ht : 3 ≤ t) (h : H.thermal (2 * t) (2 * t) (2 * t) t ≤ 1 / 54000) :
    defect Z t ≤ 1 / 1000 := by
  have h2 : 3 ≤ 2 * t := by omega
  have h3 : 3 ≤ 3 * t := by omega
  have a := triple_side (H.box.first _ _ h2 h2) ht
  have b := triple_side (H.box.second _ _ h3 h2) ht
  have c := triple_side (H.box.third _ _ h3 h3) ht
  change fold Z (3 * t) (3 * t) (3 * t) t ≤ _
  rw [fold_eq H]
  linarith only [a, b, c, h, thermal_nonneg H h3 h3 h3 h2]

include H in
theorem defect_of_fold (ht : 3 ≤ t) (hs : fold Z (2 * t) (2 * t) (2 * t) t ≤ 1 / 24) :
    ∃ u : ℕ, t ≤ u ∧ u ≤ 640 * t ∧ defect Z u ≤ 1 / 1000 := by
  have h2 : 3 ≤ 2 * t := by omega
  have p : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  have h : BoundAt H t t := by
    simpa [BoundAt, decay, div_self p] using small_start H h2 h2 h2 ht hs
  obtain ⟨u, hu, he, step⟩ := large_scale H ht le_rfl (by omega) h
  exact ⟨u, by omega, he, to_defect H (by omega) (le_trans step (end_rate ht hu))⟩

end Thermal

lemma shortFold_eq (t : ℕ) [NeZero t] (β : ℝ) :
    fold (wilsonLogRect 1 β) (2 * t) (2 * t) (2 * t) t = shortFold t β := by
  unfold fold shortFold
  rw [wilsonLogRect_apply (by decide) β, wilsonLogRect_apply (by decide) β]
  simp only [one_mul]

theorem short_box_test : ShortBoxTest := by
  intro β t _ hβ ht hs
  rw [← shortFold_eq] at hs
  exact Thermal.defect_of_fold (wilsonTori 1 (by decide) β hβ) ht hs

theorem short_box_gap : ShortBoxGap := by
  intro β a_time t _ hβ ha ht hs
  obtain ⟨s, hts, hu, small⟩ := short_box_test hβ ht hs
  have p : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  refine ⟨log (125 / 98) / (s * a_time), div_pos (log_pos (by norm_num)) (mul_pos p ha), ?_⟩
  intro n hn
  exact wilson_transferGap_of_defect (t := s) (by omega) (by omega) hβ ha small

end Results.YMSquareBound.Range
