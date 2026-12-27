module

public import SquareGap.Range.MagneticTest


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
lemma magnetic_cont (b : ℝ) : Continuous (magnetic b) :=
  (continuous_const.mul continuous_spAction).rexp

lemma partition_pos (b : ℝ) : 0 < partition b :=
  cp_pos (a := 1) (magnetic_cont b) (fun _ => (exp_pos _).le) (exp_pos _)

lemma prob_cont (b : ℝ) : Continuous (prob b) := (magnetic_cont b).div_const _

lemma prob_pos (b : ℝ) (U : Site) : 0 < prob b U := div_pos (exp_pos _) (partition_pos _)

lemma trial_cont (b : ℝ) : Continuous (trial b) := (prob_cont b).sqrt

lemma trial_sq (b : ℝ) (U : Site) : trial b U ^ 2 = prob b U :=
  sq_sqrt (prob_pos _ _).le

lemma prob_one (b : ℝ) : (∫ U, prob b U ∂ν) = 1 := by
  simp only [prob, integral_div]
  exact div_self (partition_pos _).ne'

lemma trial_norm (b : ℝ) : (∫ U, trial b U ^ 2 ∂ν) = 1 := by
  simp only [trial_sq, prob_one]

lemma size_pos (b : ℝ) : 0 < size b := mul_pos (partition_pos _) (pow_pos (Sheet.single_pos _) _)

lemma magnetic_factor (b : ℝ) (X Y : Site) :
    exp (b * (1/2 * spAction X + 1/2 * spAction Y)) =
      partition b * trial b X * trial b Y := by
  have p := partition_pos b
  have h : (exp (b * (1/2 * spAction X + 1/2 * spAction Y)))^2 =
      (partition b * trial b X * trial b Y)^2 := by
    rw [mul_pow,mul_pow,trial_sq,trial_sq,sq,← exp_add]
    rw [show b * (1/2 * spAction X + 1/2 * spAction Y) +
      b * (1/2 * spAction X + 1/2 * spAction Y) = b * spAction X + b * spAction Y by ring,
      exp_add,prob,prob,magnetic,magnetic]
    field_simp
  have p' : 0 < trial b X := Real.sqrt_pos.mpr (prob_pos _ _)
  have p'' : 0 < trial b Y := Real.sqrt_pos.mpr (prob_pos _ _)
  exact (sq_eq_sq₀ (exp_pos _).le (by positivity)).mp h

lemma density_dot (b : ℝ) (X Y : SU2) :
    Sheet.density b X Y = exp (b * SU2.inner X Y) / Sheet.single b := by
  rw [Sheet.density,Sheet.dot_symm,Sheet.dot_trace,normTrace_mul_inv_eq_inner]

lemma edge_card : Fintype.card Edge = 192 := by
  simp [Edge, EdgeRect, VertexRect, Fintype.card_prod]

lemma electric_prod (b : ℝ) (X Y : Site) (g : GaugeRect 4 4 4) :
    (∏ e : Edge, Sheet.density b (X e) (gaugeAct g Y e)) =
      exp (b * tempAction X Y g) / Sheet.single b ^ 192 := by
  simp only [density_dot,prod_div_distrib,prod_const,card_univ,edge_card,
    tempAction_eq_sum_inner,Finset.mul_sum,Real.exp_sum]

lemma electric_eq (b : ℝ) (X Y : Site) :
    K b X Y = size b * trial b X * trial b Y * electric b X Y := by
  have q := Sheet.single_pos b
  unfold K wilsonKernel electric
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with g
  rw [electric_prod, stepAction, mul_add b, exp_add, magnetic_factor, size]
  field_simp

lemma electric_cont (b : ℝ) : Continuous (fun p : Site × Site => electric b p.1 p.2) := by
  have e (p : Site × Site) : electric b p.1 p.2 =
      K b p.1 p.2 / (size b * trial b p.1 * trial b p.2) := by
    have q := size_pos b
    have q' : 0 < trial b p.1 := Real.sqrt_pos.mpr (prob_pos _ _)
    have q'' : 0 < trial b p.2 := Real.sqrt_pos.mpr (prob_pos _ _)
    rw [electric_eq]
    field_simp
  simp_rw [e]
  exact (continuous_wilsonKernel _ _ _ b).div
    ((continuous_const.mul ((trial_cont b).comp continuous_fst)).mul
      ((trial_cont b).comp continuous_snd)) (fun p => by
        have q := size_pos b
        have q' : 0 < trial b p.1 := Real.sqrt_pos.mpr (prob_pos _ _)
        have q'' : 0 < trial b p.2 := Real.sqrt_pos.mpr (prob_pos _ _)
        exact (mul_pos (mul_pos q q') q'').ne')

end Results.YMSquareBound.Range.Cubic
