module

public import SquareGap.Range.SeriesRemainder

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

lemma exp_cubic (x : ℝ) :
    1 + x + x^2/2 + x^3/6 ≤ Real.exp x := by
  let f (z : ℝ) := (1 + z + z^2/2 + z^3/6) * Real.exp (-z)
  let d (z : ℝ) := -(z^3/6) * Real.exp (-z)
  have h (z : ℝ) : HasDerivAt f (d z) z := by
    have u := hasDerivAt_id' z
    refine ((((u.const_add 1).add ((u.pow 2).div_const 2)).add
      ((u.pow 3).div_const 6)).mul (u.neg.exp)).congr_deriv ?_
    simp only [d,Pi.add_apply,Pi.neg_apply,Pi.pow_apply]
    ring
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (h z).continuousAt
  have l : f x ≤ f 0 := by
    rcases le_total x 0 with k|k
    · have a : MonotoneOn f (Set.Iic 0) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Iic _) hc.continuousOn
          (fun z _ => (h z).hasDerivWithinAt) ?_
        intro z hz
        have g : z ≤ 0 := interior_subset hz
        unfold d
        exact mul_nonneg (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
          (Odd.pow_nonpos (by decide : Odd 3) g) (by norm_num))) (Real.exp_pos _).le
      exact a k (by simp) k
    have a : AntitoneOn f (Set.Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Ici _) hc.continuousOn
        (fun z _ => (h z).hasDerivWithinAt) ?_
      intro z hz
      have g : 0 ≤ z := interior_subset hz
      unfold d
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le
    exact a (by simp) k k
  unfold f at l
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at l
  simpa using l

lemma normalizer_control (hb : 0 ≤ b) : (1 - b^2/8) * Sheet.single b ≤ 1 := by
  have hc : Continuous Sheet.single := by
    have e : Sheet.single = fun u => ∫ v, Real.exp (u * dot v 1) ∂su2Haar :=
      funext fun u => (Sheet.raw_integral u 1).symm
    rw [e]
    exact cp (continuous_fst.mul ((dot_fun 1).comp continuous_snd)).rexp
  let f (u : ℝ) := (1 - u^2/8) * Sheet.single u
  let d (u : ℝ) := Sheet.single u * ((su2Mean u-u/4) - u^2/8 * su2Mean u)
  have h (u : ℝ) (hu : 0 < u) : HasDerivAt f (d u) u := by
    refine (((((hasDerivAt_id' u).pow 2).div_const 8).const_sub 1).mul (single_diff hu)).congr_deriv ?_
    simp only [d,Pi.pow_apply]
    ring
  have g : AntitoneOn f (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Ici _)
      ((continuous_const.sub ((continuous_id.pow 2).div_const 8)).mul hc).continuousOn ?_ ?_
    · intro u hu
      rw [interior_Ici] at hu
      exact (h u hu).hasDerivWithinAt
    intro u hu
    have p : 0 ≤ u := interior_subset hu
    exact mul_nonpos_of_nonneg_of_nonpos (Sheet.single_pos _).le
      (sub_nonpos.mpr (le_trans (sub_nonpos.mpr (mean_quarter p))
        (mul_nonneg (by positivity) (mean_nn p))))
  simpa only [f,Sheet.single_zero,zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero,mul_one] using
    g (by simp : (0:ℝ) ∈ Set.Ici 0) hb hb

lemma small_size (hm : m ∈ Set.Icc (0:ℝ) (27/125)) : m^2 ≤ 1/20 :=
  (pow_le_pow_left₀ hm.1 hm.2 2).trans (by norm_num)

lemma exp_angular (hm : m ∈ Set.Icc (0:ℝ) (27/125)) (hx : |x| ≤ 1) :
    1 + 4*m*x + (21/4 * x^2 - 7/8)*m^2 + 2*m^3*|x| + m^4/2 ≤
      (1-7/10*m^2) * Real.exp (4*m*x) := by
  let c := 1-7/10*m^2
  have t := small_size hm
  have p := hm.1
  have a : 24/25 ≤ c := by unfold c; linarith
  have k : 0 ≤ c := by linarith
  have l : 21/4*x^2 - 7/8 + 2*m*|x| + m^2/2 ≤
      -(7/10)*(1+4*m*x) + c*(8+32/3*m*x)*x^2 := by
    rcases le_total 0 x with h|h
    · have d : 192/25 ≤ c * (8+32/3*m*x) := by
        linarith only [a,mul_nonneg k (mul_nonneg p h)]
      rw [abs_of_nonneg h]
      linarith only [t,mul_le_mul_of_nonneg_right d (sq_nonneg x),
        mul_le_mul_of_nonneg_right hm.2 h,sq_nonneg (x-16/75)]
    have b : -27/125 ≤ m*x := by
      linarith only [hm.2,mul_le_mul_of_nonneg_left (abs_le.mp hx).1 p]
    have d : 21/4 ≤ c * (8+32/3*m*x) := by
      linarith only [a,mul_le_mul_of_nonneg_left b k]
    rw [abs_of_nonpos h]
    linarith only [t,mul_le_mul_of_nonneg_right d (sq_nonneg x),mul_nonpos_of_nonneg_of_nonpos p h]
  apply le_trans _ (mul_le_mul_of_nonneg_left (exp_cubic (4*m*x)) k)
  have f := mul_le_mul_of_nonneg_right l (sq_nonneg m)
  unfold c at f ⊢
  linarith only [f]

lemma exp_comparison (hm : m ∈ Set.Icc (0:ℝ) (27/125)) (x y : SU2) :
    (1-7/10*m^2) * Real.exp (4*m*dot x y) ≤ (1+3*m^2/2)*density (4*m) x y := by
  have h := normalizer_control (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hm.1)
  have s := small_size hm
  have k : 0 < 1-2*m^2 := by linarith
  have q : (1-7/10*m^2) * Sheet.single (4*m) ≤ 1+3*m^2/2 := by
    apply (mul_le_mul_iff_right₀ k).mp
    have d : 0 ≤ 1-7/10*m^2 := by linarith
    linarith only [mul_le_mul_of_nonneg_left h d,
      mul_le_mul_of_nonneg_right s (sq_nonneg m),sq_nonneg m]
  rw [density,Sheet.dot_symm y x,← mul_div_assoc,le_div_iff₀ (Sheet.single_pos _),mul_right_comm]
  exact mul_le_mul_of_nonneg_right q (Real.exp_pos _).le

end Results.YMSquareBound.Range.Ball
