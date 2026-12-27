module

public import SquareGap.Range.TripleEnvelope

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

lemma second_linear (hr : 0 ≤ r) : step 1 r ≤ r/6 := by
  rcases hr.eq_or_lt with h|h
  · rw [← h,step_zero]; norm_num
  have g := step_linear 1 h
  norm_num at g
  exact g.le

lemma second_by_pin (hr : 0 ≤ r) : su2WilsonRatio r 2 ≤ r^2/24 := by
  rw [step_mul 1 hr,first_coeff]
  exact (mul_le_mul (mean_quarter hr) (second_linear hr) (step_nn _ hr)
    (div_nonneg hr (by norm_num))).trans_eq (by ring)

lemma smooth_one (hm : m ∈ Set.Icc (0:ℝ) (27/125)) :
    0 ≤ su2Mean (4*m) ∧ su2Mean (4*m) ≤ m ∧
    m - su2Mean (4*m) ≤ 2/3*m^3 := by
  have p := hm.1
  have q : 0 ≤ 4*m := by positivity
  have g := mean_nn q
  have z : su2Mean (4*m) ≤ m := (mean_quarter q).trans_eq (by ring)
  refine ⟨g,z,?_⟩
  have k := step_id 0 q
  rw [step_first q] at k
  push_cast at k
  have l := mul_le_mul z (second_linear q) (step_nn 1 q) p
  linarith only [k,mul_le_mul_of_nonneg_left l p]

lemma smooth_two (hm : m ∈ Set.Icc (0:ℝ) (27/125)) :
    12/25*m^2 ≤ su2WilsonRatio (4*m) 2 ∧ su2WilsonRatio (4*m) 2 ≤ 2/3*m^2 := by
  have p := hm.1
  have q : 0 ≤ 4*m := by positivity
  obtain ⟨a,_,h⟩ := smooth_one hm
  refine ⟨?_,(second_by_pin q).trans_eq (by ring)⟩
  have l : 9/10*m ≤ su2Mean (4*m) := by
    linarith only [h,p,mul_le_mul_of_nonneg_right (small_size hm) p]
  rw [step_mul 1 q,first_coeff]
  apply le_trans _ (mul_le_mul_of_nonneg_left (second_lower q) a)
  linarith only [pow_le_pow_left₀ (by positivity) l 2,sq_nonneg m]

lemma smoothed_bessel (hm : m ∈ Set.Icc (0:ℝ) (27/125))
    (hb : 0 ≤ b) (hu : b ≤ 13/20) : su2Mean b ≤ 13/80 ∧ su2WilsonRatio b 2 ≤ 9/500 ∧
    4 * su2Mean b * (m-su2Mean (4*m)) ≤ 1/10*m^2 := by
  have p := hm.1
  have c := mean_nn hb
  have e : su2Mean b ≤ 13/80 := by linarith [mean_quarter hb]
  refine ⟨e,?_,?_⟩
  · apply (second_by_pin hb).trans
    linarith only [pow_le_pow_left₀ hb hu 2]
  obtain ⟨_,g,h⟩ := smooth_one hm
  linarith only [mul_le_mul e h (sub_nonneg.mpr g) (by norm_num : (0:ℝ) ≤ 13/80),
    mul_le_mul_of_nonneg_right hm.2 (sq_nonneg m),sq_nonneg m]

def lowTerms (b u v x : ℝ) :=
  1 + 4 * su2Mean b * u * x + 3 * su2WilsonRatio b 2 * v * chebyshevU 2 x

lemma smooth_terms {a : ℕ → ℝ} {K : SU2 → SU2 → ℝ} (h : Expansion a K)
    (hm : m ∈ Set.Icc (0:ℝ) (27/125)) (h0 : a 0 = 1) (ha : a 3 ≤ m^3)
    (hr : ∀ n, 3 ≤ n → a (n+1) ≤ a n * m)
    (hb : 0 ≤ b) (hu : b ≤ 13/20) (x y : SU2) :
    |smear b K x y - lowTerms b (a 1) (a 2) (dot x y)| ≤ m^2 / 60 := by
  have f := smooth_remainder h hm ha hr hb hu x y
  have z : ∑ i ∈ Finset.range 3, angularTerm (fun n => su2WilsonRatio b n * a n) (dot x y) i =
      lowTerms b (a 1) (a 2) (dot x y) := by
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,angularTerm,su2WilsonRatio_zero,
      first_coeff,h0,chebyshevU,lowTerms]
    push_cast
    ring
  exact z ▸ f

end Results.YMSquareBound.Range.Ball
