module

public import SquareGap.Range.CubicExponential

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

lemma quad_term (hr : PinSize r) (hs : PinSize s) (ht : PinSize t) (hx : |x| ≤ 1) :
    3 * weight3 r s t 2 * chebyshevU 2 x ≤
      (21/4 * x^2 - 7/8)*averageSize r s t ^ 2 := by
  obtain ⟨hl,hu⟩ := weight3_second hr hs ht
  have g : 0 ≤ 1-x^2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hx 2
    simpa [sq_abs] using sub_nonneg.mpr this
  have h : chebyshevU 2 x = 4*x^2-1 := by simp [chebyshevU]; ring
  rw [h]
  linarith only [mul_le_mul_of_nonneg_right hl g,mul_le_mul_of_nonneg_right hu (sq_nonneg x),
    sq_nonneg (averageSize r s t),mul_nonneg (sq_nonneg x) (sq_nonneg (averageSize r s t))]

lemma cubic_term (hr : PinSize r) (hs : PinSize s) (ht : PinSize t) (hx : |x| ≤ 1) :
    4 * weight3 r s t 3 * chebyshevU 3 x ≤ 2*averageSize r s t ^ 3*|x| := by
  have a : x^2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have g : |chebyshevU 3 x| ≤ |x| * 4 := by
    have h : chebyshevU 3 x = x*(8*x^2-4) := by simp [chebyshevU]; ring
    rw [h,abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (by constructor <;> linarith [sq_nonneg x])) (abs_nonneg _)
  have p := weight3_nn hr hs ht 3
  linarith only [mul_le_mul_of_nonneg_left ((le_abs_self _).trans g) p,
    mul_le_mul_of_nonneg_right (weight3_third hr hs ht) (abs_nonneg x),mul_nonneg p (abs_nonneg x)]

theorem triple_upper : TripleUpper := by
  intro r s t hr hs ht x y m
  have u := pin_range hr hs ht
  have q := Sheet.dot_bound x y
  apply le_trans _ (exp_comparison u x y)
  apply le_trans _ (exp_angular u q)
  have f := (abs_le.mp (triple_remainder hr hs ht x y)).2
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,angularTerm,weight3_zero,
    weight3_one,show ∀ z, chebyshevU 0 z = 1 from fun _ => rfl,
    show ∀ z, chebyshevU 1 z = 2*z from fun _ => rfl] at f
  push_cast at f
  linarith only [f,quad_term hr hs ht q,cubic_term hr hs ht q]

end Results.YMSquareBound.Range.Ball
