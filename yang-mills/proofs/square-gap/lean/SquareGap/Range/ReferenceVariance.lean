module

public import SquareGap.Range.StapleMean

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
open scoped RealInnerProductSpace
open Layers
open Sheet (dot density)

variable {E : Type} [Fintype E] [DecidableEq E]

lemma shift_square (S : Fun E) {F : (E → SU2) → ℝ} (hf : Continuous F) (z : ℝ) :
    gibbsExpect S (fun U => (F U - z)^2) =
      gibbsExpect S (fun U => (F U)^2) - 2*z * gibbsExpect S F + z^2 := by
  let G : Fun E := ⟨fun U => F U ^2 - 2*z*F U,
    (hf.pow 2).sub (continuous_const.mul hf)⟩
  have eg : gibbsExpect S G = gibbsExpect S (fun U => (F U)^2) - 2*z*gibbsExpect S F := by
    exact (gibbsExpect_sub (measurable S) (bounded S)
      (measurable (⟨fun U => F U ^2,hf.pow 2⟩ : Fun E))
      (bounded (⟨fun U => F U ^2,hf.pow 2⟩ : Fun E))
      (measurable (⟨fun U => 2*z*F U,continuous_const.mul hf⟩ : Fun E))
      (bounded (⟨fun U => 2*z*F U,continuous_const.mul hf⟩ : Fun E))).trans
      (congrArg (_ - ·) (gibbsExpect_const_mul _))
  have eq : (fun U => (F U-z)^2) = fun U => G U + z^2 := by
    funext U
    change _ = (F U ^ 2 - 2*z*F U) + _
    ring
  rw [eq,← eg]
  exact (gibbsExpect_add (measurable S) (bounded S) (measurable G) (bounded G)
    (measurable (ContinuousMap.const _ (z^2) : Fun E))
    (bounded (ContinuousMap.const _ (z^2) : Fun E))).trans
    (congrArg (_ + ·) (gibbsExpect_const (measurable S) (bounded S) _))

lemma shift_min (S : Fun E) {F : (E → SU2) → ℝ} (hf : Continuous F) (z : ℝ) :
    gibbsExpect S (fun U => (F U)^2) - (gibbsExpect S F)^2 ≤
      gibbsExpect S (fun U => (F U - z)^2) := by
  rw [shift_square S hf]
  nlinarith [sq_nonneg (z - gibbsExpect S F)]

variable {a b C q : ℝ} {u : SU2} {K : SU2 → ℝ} {T : Fun (Fin 2)}

lemma regression_bound (h : JointLaw T (fun w => w 0) (fun w => w 1) C a b u K)
    (hc : 0 < C) (ht : Linked T q) (f : Obs) :
    ∃ z, jointTest a b u K (fun _ y => (regression a b u f y - z)^2) ≤
      q^2 * jointTest a b u K (fun x _ => f x ^2) := by
  let g := regression a b u f
  let z := gibbsExpect T (fun w => g (w 1))
  let v := gibbsExpect T (fun w => g (w 1)^2) - z^2
  have ci : Continuous (fun w : Fin 2 → SU2 => g (w 1)) := g.continuous.comp (continuous_apply 1)
  have he : gibbsExpect T (fun w => (g (w 1)-z)^2) = v := by
    rw [shift_square T ci]
    unfold v z
    ring
  have hv : 0 ≤ v := by
    rw [← he]
    exact mul_nonneg (inv_nonneg.mpr (gibbsPartition_pos (measurable T) (bounded T)).le)
      (integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
  have hm := regression_moments h f
  have m : v^2 ≤ q^2 * ((gibbsExpect T (fun w => f (w 0)^2) - z^2) * v) := by
    have r := ht f g
    rw [hm.1,hm.2,← sq] at r
    exact r
  have vx : v ≤ q^2 * gibbsExpect T (fun w => f (w 0)^2) := by
    rcases hv.eq_or_lt with h'|h'
    · rw [← h']
      exact mul_nonneg (sq_nonneg _) (mul_nonneg
        (inv_nonneg.mpr (gibbsPartition_pos (measurable T) (bounded T)).le)
        (integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)))
    rw [sq v,← mul_assoc] at m
    exact (le_of_mul_le_mul_right m h').trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sq_nonneg _))
  refine ⟨z,(mul_le_mul_iff_right₀ hc).mp ?_⟩
  rw [mul_left_comm C (q^2),← h (fun x _ => f x^2) ((f.continuous.pow 2).comp continuous_fst),
    ← h (fun _ y => (g y - z)^2)
      (((g.continuous.sub continuous_const).pow 2).comp continuous_snd),he]
  exact vx

end Results.YMSquareBound.Range.Ball
