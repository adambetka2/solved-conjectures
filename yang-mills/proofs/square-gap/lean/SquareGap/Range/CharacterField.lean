module

public import SquareGap.Range.AngularTest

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

open Sheet (dot)

lemma char_mean (x y : SU2) (b : ℝ) (n : ℕ) :
    (∫ g, chebyshevU n (dot g y) * Real.exp (b * dot g x) ∂su2Haar) =
      wilsonCharCoeff b n * (chebyshevU n (dot x y) / ((n : ℝ)+1)) := by
  have h := exp_int (μ := su2Haar) (f := fun g => chebyshevU n (dot g y))
    (g := fun g => b * dot g x) ((chebyshevU_continuous n).comp (dot_fun y))
    (continuous_const.mul (dot_fun x))
  rw [← h.tsum_eq,wilsonCharCoeff_eq_tsum,← tsum_mul_right]
  refine tsum_congr fun k => ?_
  have e (g : SU2) : chebyshevU n (dot g y) * ((b * dot g x)^k / k.factorial) =
      b^k / k.factorial * (dot g x ^ k * chebyshevU n (dot g y)) := by
    rw [mul_pow]
    ring
  simp_rw [e,integral_const_mul]
  rw [← mixedChar,mixed_formula,scalar]
  ring

lemma character_expect {V : Fin 4 → ℝ} {x : SU2}
    (h : V = fun j => √(qnormSq V) * x.1 j) (y : SU2) (n : ℕ) :
    su2Expect V (fun g => chebyshevU n (dot g y)) =
      su2WilsonRatio (√(qnormSq V)) n * chebyshevU n (dot x y) := by
  have e (g : SU2) : qdot g.1 V = √(qnormSq V) * dot g x := by
    conv_lhs => rw [h]
    unfold Sheet.dot qdot
    ring
  unfold su2Expect su2Z
  simp_rw [e]
  rw [char_mean,Sheet.raw_integral,su2WilsonRatio,constant_coeff, div_mul_eq_div_div]
  ring

lemma step_id (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    step n b * (2*((n : ℝ)+2) + b * step (n+1) b) = b := by
  rcases hb.eq_or_lt with h|h
  · rw [← h,step_zero,zero_mul]
  have p := su2BesselI_pos (n+1) h
  have q := su2BesselI_pos (n+2) h
  have e := su2BesselI_sub_eq_mul h.ne' (n+1)
  push_cast at e
  rw [div_mul_eq_mul_div,eq_div_iff h.ne'] at e
  unfold step
  field_simp
  linear_combination -e

def upperStep (n : ℕ) (b : ℝ) : ℝ :=
  b / (2*((n : ℝ)+2) + b * (b / (2*((n : ℝ)+3) + b * (b / (2*((n : ℝ)+4))))))

lemma step_upper (n : ℕ) {b : ℝ} (hb : 0 < b) : step n b ≤ upperStep n b := by
  have eq (m : ℕ) : step m b = b / (2*((m : ℝ)+2) + b * step (m+1) b) :=
    (eq_div_iff (by have := step_pos (m+1) hb; positivity)).mpr (step_id m hb.le)
  have p := step_pos (n+2) hb
  have d := step_linear (n+2) hb
  have q := step_pos (n+1) hb
  unfold upperStep
  rw [eq n]
  refine div_le_div_of_nonneg_left hb.le (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hb.le))
  rw [eq (n+1)]
  push_cast at d ⊢
  rw [show (n : ℝ)+1+2 = n+3 by ring]
  rw [show (n : ℝ)+2+2 = n+4 by ring] at d
  exact div_le_div_of_nonneg_left hb.le (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left d.le hb.le))

lemma ratio_four {b : ℝ} (hb : 0 ≤ b) (h : b ≤ 73/20) : su2WilsonRatio b 4 ≤ 1/24 := by
  have e (i : ℕ) : step i b ≤ upperStep i (73/20) :=
    (step_mono i hb (hb.trans h) h).trans (step_upper i (by norm_num))
  rw [step_mul 3 hb,step_mul 2 hb,step_mul 1 hb,step_mul 0 hb,su2WilsonRatio_zero,one_mul]
  have p := step_nn 0 hb
  have q := step_nn 1 hb
  have r := step_nn 2 hb
  have s := step_nn 3 hb
  calc
    _ ≤ upperStep 0 (73/20) * upperStep 1 (73/20) * upperStep 2 (73/20) *
        upperStep 3 (73/20) := by gcongr <;> first | apply e | norm_num [upperStep]
    _ ≤ _ := by norm_num [upperStep]

theorem source : Direction.Source := by
  intro V w h
  obtain ⟨x,hx⟩ := exists_dir V
  change su2Expect V (fun g => chebyshevU 4 (dot g w)) ≤ _
  rw [character_expect hx]
  have t : |dot x w| ≤ 1 := by rw [Sheet.dot_trace]; exact SU2.abs_normTrace_le_one _
  have s := (le_abs_self _).trans (abs_chebyshevU_le_of_abs_le_one 4 t)
  have f := mul_le_mul_of_nonneg_left s (ratio_nn (Real.sqrt_nonneg (qnormSq V)) 4)
  push_cast at f
  linarith [ratio_four (Real.sqrt_nonneg _) h]

end Results.YMSquareBound.Range.Ball
