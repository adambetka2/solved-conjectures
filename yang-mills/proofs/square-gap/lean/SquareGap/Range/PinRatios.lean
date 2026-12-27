module

public import SquareGap.Range.TripleTest

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin

open Gromov.Quantum.ThermalScale (ci cp)
open YMMassGap.Opposite.Field YMMassGap.ScaleAnomaly YMMassGap.Strings

namespace Results.YMSquareBound.Range.Ball
open Sheet (dot density)

variable {r s t b m x : ℝ}

lemma mean_quarter (hr : 0 ≤ r) : su2Mean r ≤ r/4 := by
  rcases hr.eq_or_lt with h|h
  · rw [← h,mean_zero]; norm_num
  rw [← step_first hr]
  have e := (step_linear 0 h).le
  norm_num at e
  exact e

lemma pin_mean (hr : PinSize r) : su2Mean r ≤ 3/5 := by
  refine (mean_ordered hr.1 hr.2).trans ?_
  rw [← step_first (by norm_num)]
  exact (step_upper _ (by norm_num)).trans (by norm_num [upperStep])

lemma pin_scale (n : ℕ) {c : ℝ} (hr : PinSize r) (hc : 0 ≤ c)
    (h : upperStep n (13/4) ≤ c * (59/100)) : step n r ≤ c * su2Mean r := by
  have g : 59/100 ≤ su2Mean (13/4) :=
    le_trans (by norm_num [lowMean]) (mean_bounds (r := 13/4) (by norm_num)).1
  apply (mul_le_mul_iff_left₀ (lt_of_lt_of_le (by norm_num : (0:ℝ) < 59/100) g)).mp
  have k := (step_upper n (b := 13/4) (by norm_num)).trans (h.trans (mul_le_mul_of_nonneg_left g hc))
  rw [mul_right_comm c]
  exact (step_scale n hr.1 hr.2).trans (mul_le_mul_of_nonneg_right k (mean_nn hr.1))

lemma second_lower (hr : 0 ≤ r) : 2/3 * su2Mean r ≤ step 1 r := by
  have f := step_id 0 hr
  have g := step_id 1 hr
  rw [step_first hr] at f
  norm_num at f g
  have k : step 2 r ≤ su2Mean r := (step_decreasing hr (by decide : 0 ≤ 2)).trans_eq (step_first hr)
  have p := mul_le_mul_of_nonneg_left k (mul_nonneg hr (step_nn 1 hr))
  linarith only [f,g,p]

lemma pin_second (hr : PinSize r) : step 1 r ≤ 39/50 * su2Mean r :=
  pin_scale 1 hr (by norm_num) (by norm_num [upperStep])

lemma pin_third (hr : PinSize r) : step 2 r ≤ 5/8 * su2Mean r :=
  pin_scale 2 hr (by norm_num) (by norm_num [upperStep])

lemma pin_fourth (hr : PinSize r) {n : ℕ} (h : 3 ≤ n) : step n r ≤ 13/25 * su2Mean r :=
  (step_decreasing hr.1 h).trans (pin_scale 3 hr (by norm_num) (by norm_num [upperStep]))

lemma pin_range (hr : PinSize r) (hs : PinSize s) (ht : PinSize t) :
    averageSize r s t ∈ Set.Icc (0:ℝ) (27/125) := by
  have a := mean_nn hr.1
  have c := mean_nn hs.1
  have d := mean_nn ht.1
  unfold averageSize
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ (3:ℝ)/5 * (3/5) * (3/5) := by gcongr <;> apply pin_mean <;> assumption
    _ = _ := by norm_num

def weight3 (r s t : ℝ) (n : ℕ) := su2WilsonRatio r n * su2WilsonRatio s n * su2WilsonRatio t n

lemma weight3_nn (hr : PinSize r) (hs : PinSize s) (ht : PinSize t) (n : ℕ) :
    0 ≤ weight3 r s t n :=
  mul_nonneg (mul_nonneg (ratio_nn hr.1 _) (ratio_nn hs.1 _)) (ratio_nn ht.1 _)

lemma weight3_zero (r s t : ℝ) : weight3 r s t 0 = 1 := by simp [weight3,su2WilsonRatio_zero]

lemma weight3_one (r s t : ℝ) : weight3 r s t 1 = averageSize r s t := by
  simp only [weight3,first_coeff,averageSize]

lemma weight3_step (hr : PinSize r) (hs : PinSize s) (ht : PinSize t) (n : ℕ) :
    weight3 r s t (n+1) = weight3 r s t n * (step n r * step n s * step n t) := by
  unfold weight3
  rw [step_mul n hr.1,step_mul n hs.1,step_mul n ht.1]
  ring

lemma triple_le (hr : PinSize r) (hs : PinSize s) (ht : PinSize t) (n : ℕ) {c : ℝ}
    (h : ∀ {a : ℝ}, PinSize a → step n a ≤ c * su2Mean a) :
    weight3 r s t (n+1) ≤ weight3 r s t n * (c^3 * averageSize r s t) := by
  rw [weight3_step hr hs ht]
  apply mul_le_mul_of_nonneg_left _ (weight3_nn hr hs ht _)
  have p := step_nn n hr.1
  have q := step_nn n hs.1
  have l := step_nn n ht.1
  have x := h hr
  have y := h hs
  have z := h ht
  have x0 := p.trans x
  have y0 := q.trans y
  have z0 := l.trans z
  rw [show c^3 * averageSize r s t = (c * su2Mean r) * (c * su2Mean s) * (c * su2Mean t)
    by unfold averageSize; ring]
  gcongr

lemma weight3_second (hr : PinSize r) (hs : PinSize s) (ht : PinSize t) :
    8/27 * averageSize r s t ^ 2 ≤ weight3 r s t 2 ∧
    weight3 r s t 2 ≤ 12/25 * averageSize r s t ^ 2 := by
  constructor
  · rw [weight3_step hr hs ht 1,weight3_one]
    rw [show 8/27 * averageSize r s t ^ 2 = averageSize r s t *
      ((2/3 * su2Mean r) * (2/3 * su2Mean s) * (2/3 * su2Mean t)) by unfold averageSize; ring]
    have a := mean_nn hr.1
    have d := mean_nn hs.1
    have e := mean_nn ht.1
    have l := step_nn 1 hr.1
    have f := step_nn 1 ht.1
    have g := step_nn 1 hs.1
    have q := (pin_range hr hs ht).1
    gcongr <;> apply second_lower <;> exact ‹PinSize _›.1
  apply (triple_le hr hs ht 1 pin_second).trans
  rw [weight3_one]
  nlinarith only [sq_nonneg (averageSize r s t)]

lemma weight3_third (hr : PinSize r) (hs : PinSize s) (ht : PinSize t) :
    weight3 r s t 3 ≤ 3/25 * averageSize r s t ^ 3 := by
  have p := (pin_range hr hs ht).1
  apply (triple_le hr hs ht 2 pin_third).trans
  apply (mul_le_mul_of_nonneg_right (weight3_second hr hs ht).2 (by positivity)).trans
  linarith only [pow_nonneg p 3]

lemma weight3_fourth (hr : PinSize r) (hs : PinSize s) (ht : PinSize t) :
    weight3 r s t 4 ≤ 9/500 * averageSize r s t ^ 4 := by
  have p := (pin_range hr hs ht).1
  apply (triple_le hr hs ht 3 (fun h => pin_fourth h le_rfl)).trans
  apply (mul_le_mul_of_nonneg_right (weight3_third hr hs ht) (by positivity)).trans
  linarith only [pow_nonneg p 4]

end Results.YMSquareBound.Range.Ball
