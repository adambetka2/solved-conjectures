module

public import SquareGap.Range.ElectricModes
public import SquareGap.Range.ElectricCost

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
variable {b : ℝ} {w : Site → ℝ}

lemma trial_pos (b : ℝ) (X : Site) : 0 < trial b X := Real.sqrt_pos.mpr (prob_pos _ _)

lemma denominator (hb : 0 ≤ b) (hw : Continuous w) :
    2 * probMean b (through b w) - (∫ X, w X * through b w X ∂ν) ≤ normMean b := by
  let g (X : Site) := w X / trial b X
  have cg : Continuous g := hw.div (trial_cont b) fun X => (trial_pos _ _).ne'
  have actg (X : Site) : act b g X = size b * trial b X * through b w X := by
    unfold act through
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with Y
    rw [electric_eq]
    unfold g
    have := trial_pos b Y
    field_simp
  have mc : (∫ X, trial b X * act b g X ∂ν) = size b * probMean b (through b w) := by
    unfold probMean
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with X
    rw [actg, ← trial_sq]
    ring
  have mg : moment b g = size b * ∫ X, w X * through b w X ∂ν := by
    unfold moment
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with X
    rw [actg]
    unfold g
    have := trial_pos b X
    field_simp
  let v : Site → ℝ := fun X => trial b X - 1 * g X
  have cv : Continuous v := (trial_cont b).sub (continuous_const.mul cg)
  have nn : 0 ≤ moment b v := by
    have a := wilsonTransferCLM_nonneg 4 4 4 hb (toLpCont (μ := ν) v cv)
    rw [form_eq b cv cv] at a
    exact a
  unfold v at nn
  rw [moment_linear b (trial_cont b) cg,mc,mg,moment_trial] at nn
  apply (mul_le_mul_iff_right₀ (size_pos b)).mp
  linarith only [nn]

def linear (d : ℝ) (X : Site) : ℝ := 1 + d * spAction X

lemma linear_cont (d : ℝ) : Continuous (linear d) :=
  continuous_const.add (continuous_const.mul continuous_spAction)

lemma through_linear (hb : 0 ≤ b) (d : ℝ) :
    through b (linear d) = linear (d * su2Mean b ^ 4) := by
  funext X
  have c := row_cont (k := electric b) (electric_cont b) X
  have h := through_one b X
  have g := through_action hb X
  unfold through at h g ⊢
  simp only [linear,add_mul,mul_assoc]
  rw [integral_add,integral_const_mul d,g,h]
  · exact ci (continuous_const.mul c)
  · exact ci (continuous_const.mul (continuous_spAction.mul c))

lemma linear_pair (c d : ℝ) :
    (∫ X, linear c X * linear d X ∂ν) = 1 + (c*d) * 48 := by
  have e (X : Site) : linear c X * linear d X =
      1 + (c+d) * spAction X + (c*d) * spAction X ^ 2 := by unfold linear; ring
  have hs : Continuous (fun X : Site => spAction X) := continuous_spAction
  simp_rw [e]
  rw [integral_add,integral_add,integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_const_mul,action_zero,action_second]
  · ring
  · exact integrable_const _
  · exact ci (continuous_const.mul hs)
  · exact ci (continuous_const.add (continuous_const.mul hs))
  · exact ci (continuous_const.mul (hs.pow 2))

lemma linear_prob (b d : ℝ) :
    probMean b (linear d) = 1 + d * probMean b spAction := by
  unfold probMean linear
  simp_rw [mul_add,mul_one,mul_left_comm (prob b _) d]
  rw [integral_add,prob_one,integral_const_mul]
  · exact ci (prob_cont _)
  · exact ci (continuous_const.mul ((prob_cont _).mul continuous_spAction))

theorem electric_bound : ElectricBound := by
  intro b hb
  have k := denominator hb (linear_cont (4 * su2Mean b))
  rw [through_linear hb,linear_pair,linear_prob] at k
  have hn : 0 ≤ su2Mean b := by
    rcases hb.eq_or_lt with h|h
    · rw [← h,Ball.mean_zero]
    exact (Sheet.mean_pos h).le
  linarith only [k,mul_le_mul_of_nonneg_left (magnetic_action hb) (pow_nonneg hn 5)]

theorem electric_gap : ElectricGap := gap_of_mean electric_bound

end Results.YMSquareBound.Range.Cubic
