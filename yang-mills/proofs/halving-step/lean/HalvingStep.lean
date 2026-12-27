module

public import DefectSlope

@[expose] public section
noncomputable section
set_option autoImplicit false

open YMMassGap YMMassGap.VolumeGap Results.YMPlaquetteGap

namespace Results.YMHalvingStep

def Halving (B δ : ℝ) : Prop :=
  ∀ β : ℝ, B ≤ β → ∀ t : ℕ, 3 ≤ t → rectDefect (2 * t) β ≤ rectDefect t (β - δ)

theorem defect_small_of_halving {B δ : ℝ} (hδ : 0 < δ) (h : Halving B δ)
    (window : ∀ b, B - δ ≤ b → b < B → ∃ t : ℕ, 3 ≤ t ∧ rectDefect t b ≤ 1 / 1000)
    {β : ℝ} (hβ : B - δ ≤ β) : ∃ t : ℕ, 3 ≤ t ∧ rectDefect t β ≤ 1 / 1000 := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((β - B) / δ)
  have hn' : β < B + n * δ := by rw [div_lt_iff₀ hδ] at hn; linarith
  clear hn
  induction n generalizing β with
  | zero => exact window β hβ (by simpa using hn')
  | succ n ih =>
    by_cases hB : β < B
    · exact window β hβ hB
    · push Not at hB
      obtain ⟨t, ht, hd⟩ := ih (β := β - δ) (by linarith) (by push_cast at hn'; linarith)
      exact ⟨2 * t, by omega, (h β hB t ht).trans hd⟩

theorem volume_gap_of_halving {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 3 / 5) (h : Halving (3 / 5) δ)
    {β a_time : ℝ} (hβ : 0 ≤ β) (ha : 0 < a_time) :
    ∃ (n₀ : ℕ) (hn₀ : 3 ≤ n₀) (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (hn : n₀ ≤ n),
        have : NeZero n := ⟨by omega⟩
        TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
          (wilsonTopEig n n n β) a_time m := by
  by_cases h1 : β ≤ 3 / 5
  · exact Results.YMSquareBound.wilson_volume_gap hβ h1 ha
  · push Not at h1
    obtain ⟨t, ht, hdef⟩ := defect_small_of_halving hδ h
      (fun b h0 hb => defect_of_near_cube (by linarith) (Results.YMSquareBound.near_cube hb.le)) (β := β) (by linarith)
    have tpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    exact ⟨3 * t, by omega, Real.log (125 / 98) / ((t : ℝ) * a_time),
      div_pos (Real.log_pos (by norm_num)) (mul_pos tpos ha),
      fun n hn => wilson_transferGap_of_defect ht hn hβ ha hdef⟩

end Results.YMHalvingStep
