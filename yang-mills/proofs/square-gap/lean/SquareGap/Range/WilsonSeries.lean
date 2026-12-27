module

public import SquareGap.Range.CharacterProjector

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

abbrev coeff (k n : ℕ) := su2WeylIntegral (fun z => z ^ k * chebyshevU n z)

lemma beyond {k n : ℕ} (h : k < n) : coeff k n = 0 :=
  su2WeylIntegral_pow_mul_chebyshevU_eq_zero h

lemma finite_chars (x : ℝ) (k : ℕ) :
    ∑ n ∈ Finset.range (k+1), coeff k n * chebyshevU n x = x ^ k := by
  induction k with
  | zero =>
    simp [coeff,su2WeylIntegral_one,chebyshevU]
  | succ k ih =>
    let D : ℕ → ℝ
      | 0 => 0
      | n+1 => (coeff k (n+1)*chebyshevU n x - coeff k n * chebyshevU (n+1) x)/2
    have e (n : ℕ) : coeff (k+1) n * chebyshevU n x =
        x * (coeff k n * chebyshevU n x) + (D (n+1) - D n) := by
      cases n with
      | zero =>
        simp only [D,coeff,su2WeylIntegral_pow_succ_mul_chebyshevU_zero]
        simp only [chebyshevU]
        ring
      | succ n =>
        simp only [D,coeff,su2WeylIntegral_pow_succ_mul_chebyshevU_succ,chebyshevU]
        ring
    simp_rw [e]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_range_sub,
      Finset.sum_range_succ,ih,beyond (Nat.lt_succ_self k)]
    simp only [D,beyond (show k < k+1+1 by omega),beyond (Nat.lt_succ_self k)]
    ring

lemma power_chars (x : ℝ) (k : ℕ) :
    HasSum (fun n => coeff k n * chebyshevU n x) (x ^ k) := by
  rw [← finite_chars x k]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  rw [beyond (show k < n by rw [Finset.mem_range] at hn; omega),zero_mul]

def joint (b x : ℝ) (k n : ℕ) : ℝ := b ^ k / k.factorial * coeff k n * chebyshevU n x

lemma joint_sum (b x : ℝ) (k : ℕ) :
    HasSum (joint b x k) ((b*x)^k / k.factorial) := by
  rw [mul_pow, mul_comm (b^k),mul_div_assoc,mul_comm]
  exact ((power_chars x k).mul_left (b ^ k / k.factorial)).congr_fun fun n => mul_assoc _ _ _

lemma joint_bound {b x : ℝ} (hb : 0 ≤ b) (hx : |x| ≤ 1) :
    Summable (Function.uncurry (joint b x)) := by
  have p (k n : ℕ) : 0 ≤ b ^ k / k.factorial * coeff k n :=
    mul_nonneg (by positivity) (su2WeylIntegral_pow_mul_chebyshevU_nonneg k n)
  have nn : 0 ≤ Function.uncurry (joint b 1) := by
    intro z
    simp only [Function.uncurry,joint,chebyshevU_one]
    exact mul_nonneg (p _ _) (by positivity)
  have h : Summable (Function.uncurry (joint b 1)) := by
    rw [summable_prod_of_nonneg nn]
    refine ⟨fun k => (joint_sum _ _ k).summable,?_⟩
    change Summable fun k => ∑' n, joint b 1 k n
    simp_rw [fun k => (joint_sum b 1 k).tsum_eq, mul_one]
    exact (NormedSpace.expSeries_div_hasSum_exp b).summable
  refine Summable.of_norm_bounded h ?_
  rintro ⟨k,n⟩
  simp only [Function.uncurry,joint,Real.norm_eq_abs,abs_mul (b^k / _ * _),
    abs_of_nonneg (p k n),chebyshevU_one]
  exact mul_le_mul_of_nonneg_left (abs_chebyshevU_le_of_abs_le_one n hx) (p k n)

lemma wilson_series {b x : ℝ} (hb : 0 ≤ b) (hx : |x| ≤ 1) :
    HasSum (fun n => wilsonCharCoeff b n * chebyshevU n x) (Real.exp (b*x)) := by
  have h := joint_bound hb hx
  have s : HasSum (fun n => ∑' k, joint b x k n) (Real.exp (b*x)) := by
    have e : (∑' n, ∑' k, joint b x k n) = Real.exp (b*x) := by
      rw [h.tsum_comm]
      simp_rw [fun k => (joint_sum b x k).tsum_eq]
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq
    rw [← e]
    exact h.prod_symm.prod.hasSum
  refine s.congr_fun ?_
  intro n
  rw [wilsonCharCoeff_eq_tsum,← tsum_mul_right]
  rfl

lemma constant_coeff (b : ℝ) : wilsonCharCoeff b 0 = Sheet.single b := by
  have h := angular (F := fun t => Real.exp (b*t)) (continuous_const.mul continuous_id).rexp 1
  simp only [wilsonCharCoeff,chebyshevU,mul_one,← h,Sheet.raw_integral]

lemma first_coeff (b : ℝ) : su2WilsonRatio b 1 = su2Mean b := by
  have h := angular (F := fun t => Real.exp (b*t)*chebyshevU 1 t)
    ((continuous_const.mul continuous_id).rexp.mul (chebyshevU_continuous 1)) 1
  have e (u : SU2) : qdot u.1 (fun i => b * e0Vec i) = b * Sheet.dot u 1 := by
    rw [Sheet.dot_trace,inv_one,mul_one]
    simp [qdot,e0Vec,SU2.normTrace]
    ring
  have r (u : SU2) : Real.exp (b*Sheet.dot u 1) * chebyshevU 1 (Sheet.dot u 1) =
      2 * (u.1 0 * Real.exp (b*Sheet.dot u 1)) := by
    rw [Sheet.dot_trace,inv_one,mul_one,chebyshevU]
    unfold SU2.normTrace
    ring
  unfold su2WilsonRatio
  rw [constant_coeff,wilsonCharCoeff,← h,su2Mean,su2Expect,su2Z]
  simp_rw [e,Sheet.raw_integral,r,integral_const_mul]
  push_cast
  ring

theorem char_series : CharSeries := by
  intro b hb x y
  have t : |Sheet.dot x y| ≤ 1 := by rw [Sheet.dot_trace]; exact SU2.abs_normTrace_le_one _
  rw [Sheet.density,Sheet.dot_symm y x]
  refine ((wilson_series hb t).div_const (Sheet.single b)).congr_fun ?_
  intro n
  rw [su2WilsonRatio,constant_coeff]
  have h := Sheet.single_pos b
  have e : 0 < (n : ℝ)+1 := by positivity
  field_simp

end Results.YMSquareBound.Range.Ball
