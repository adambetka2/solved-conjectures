module

public import SquareGap.Range.ElectricKernel


@[expose] public section
noncomputable section
set_option autoImplicit false

open Real Gromov.Quantum.Thermal YMMassGap YMMassGap.VolumeGap YMMassGap.ThermalBridge
open Results.YMCubeDoubling

open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open Gromov.Quantum.ThermalScale (ci cp cp_pos)
open Finset MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Results.YMSquareBound.Range.Cubic
lemma act_weight (b c : ℝ) (g : Site → ℝ) (X : Site) :
    act b (fun Y => c * trial b Y * g Y) X =
      size b * c * trial b X * probMean b (fun Y => electric b X Y * g Y) := by
  unfold act probMean
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with Y
  rw [electric_eq, ← trial_sq]
  ring

lemma act_trial (b : ℝ) (X : Site) :
    act b (trial b) X = size b * trial b X * normRow b X := by
  simpa only [one_mul,mul_one,normRow] using act_weight b 1 (fun _ => 1) X

lemma moment_trial (b : ℝ) :
    moment b (trial b) = size b * normMean b := by
  unfold moment normMean probMean
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with X
  rw [act_trial, ← trial_sq]
  ring

lemma center_trial (b : ℝ) (X : Site) :
    center b (trial b) X = fun Y =>
      size b * trial b X * trial b Y * residual b X Y := by
  funext Y
  rw [center,electric_eq,act_trial,act_trial,moment_trial,residual]
  ring

lemma cost_trial (b : ℝ) : cost b (trial b) = size b ^ 3 * normCost b := by
  unfold cost normCost
  rw [probMean, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with X
  rw [center_trial,moment,probMean, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with Y
  rw [act_weight,← trial_sq,← trial_sq]
  ring

theorem normalization : Normalization :=
  fun b => ⟨trial_norm b,moment_trial b,cost_trial b⟩

lemma gap_of_mean (h : ElectricBound) : ElectricGap := by
  intro b a hb ha hs
  have hp := size_pos b
  refine trial_gap hb ha (trial b) (trial_cont b) (trial_norm b) ?_
  rw [cost_trial,moment_trial,mul_pow]
  have u := pow_le_pow_left₀ (by positivity) (h hb) 3
  calc size b ^ 3 * normCost b ≤ size b ^ 3 *
        (3/1000 * (1 + 768 * su2Mean b ^ 6)^3) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ size b ^ 3 * (3/1000 * normMean b ^ 3) := by gcongr
    _ = _ := by ring

end Results.YMSquareBound.Range.Cubic
