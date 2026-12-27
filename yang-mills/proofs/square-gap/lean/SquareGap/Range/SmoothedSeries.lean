module

public import SquareGap.Range.PinRatios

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

def angularTerm (a : ℕ → ℝ) (x : ℝ) (n : ℕ) :=
  ((n:ℝ) + 1) * a n * chebyshevU n x

structure Expansion (a : ℕ → ℝ) (K : SU2 → SU2 → ℝ) : Prop where
  nn : ∀ i, 0 ≤ a i
  sum : ∀ x y, HasSum (angularTerm a (dot x y)) (K x y)

lemma density_expansion (hb : 0 ≤ b) :
    Expansion (su2WilsonRatio b) (density b) :=
  ⟨ratio_nn hb,char_series hb⟩

lemma harmonic_density (b : ℝ) (x y : SU2) (n : ℕ) :
    (∫ g, density b x g * chebyshevU n (dot g y) ∂su2Haar) =
      su2WilsonRatio b n * chebyshevU n (dot x y) := by
  simp_rw [Sheet.density,div_mul_eq_mul_div,mul_comm (Real.exp _),integral_div,
    char_mean,su2WilsonRatio,constant_coeff,div_mul_eq_div_div]
  ring

lemma term_bound {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hx : |x| ≤ 1) (n : ℕ) :
    |angularTerm a x n| ≤ ((n : ℝ)+1)^2 * a n := by
  rw [angularTerm,abs_mul,abs_of_nonneg (mul_nonneg (by positivity) (ha n))]
  refine (mul_le_mul_of_nonneg_left (abs_chebyshevU_le_of_abs_le_one n hx)
    (mul_nonneg (by positivity) (ha n))).trans_eq ?_
  ring

lemma Expansion.smoothed {a : ℕ → ℝ} {K : SU2 → SU2 → ℝ}
    (h : Expansion a K) (hb : 0 ≤ b) :
    Expansion (fun n => su2WilsonRatio b n * a n) (smear b K) := by
  refine ⟨fun n => mul_nonneg (ratio_nn hb _) (h.nn _),fun x y => ?_⟩
  let c := density b x
  have hc : Continuous c := Sheet.density_fixed b x
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have sm : Summable (fun n : ℕ => ((n:ℝ)+1)^2 * a n) := by
    have r := (h.sum 1 1).summable
    exact r.congr (fun n => by rw [angularTerm,Sheet.dot_diag,chebyshevU_one]; ring)
  let F (i : ℕ) (u : SU2) := c u * angularTerm a (dot u y) i
  let L (n : ℕ) := B * (((n:ℝ)+1)^2 * a n)
  have f (i : ℕ) (u : SU2) : ‖F i u‖ ≤ L i := by
    have q := hB u (Set.mem_univ _)
    unfold F
    rw [norm_mul]
    exact mul_le_mul q (by rw [Real.norm_eq_abs]; exact term_bound h.nn (Sheet.dot_bound _ _) _)
      (norm_nonneg _) ((norm_nonneg _).trans q)
  have s : HasSum (fun n => ∫ u, F n u ∂su2Haar) (smear b K x y) := by
    apply hasSum_integral_of_dominated_convergence (fun n _ => L n)
    · exact fun i => (hc.mul (continuous_const.mul
        ((chebyshevU_continuous i).comp (dot_fun y)))).aestronglyMeasurable
    · exact fun n => ae_of_all _ (f n)
    · exact ae_of_all _ (fun _ => sm.mul_left B)
    · exact integrable_const _
    exact ae_of_all _ fun u => (h.sum u y).mul_left (c u)
  refine s.congr_fun ?_
  intro n
  unfold F c angularTerm
  simp_rw [mul_left_comm (density _ _ _) (((n:ℝ)+1)*a n),integral_const_mul,harmonic_density]
  ring

lemma triple_expansion (hr : PinSize r) (hs : PinSize s) (ht : PinSize t) :
    Expansion (weight3 r s t) (tripleDensity r s t) := by
  have e : weight3 r s t = (fun n => su2WilsonRatio r n *
      (su2WilsonRatio s n * su2WilsonRatio t n)) := funext fun n => mul_assoc _ _ _
  rw [e]
  exact ((density_expansion ht.1).smoothed hs.1).smoothed hr.1

end Results.YMSquareBound.Range.Ball
