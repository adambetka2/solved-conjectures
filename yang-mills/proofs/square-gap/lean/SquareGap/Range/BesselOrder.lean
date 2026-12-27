module

public import SquareGap.Range.BesselStep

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

open Set

variable {b : ℝ}

def drop (n : ℕ) (b : ℝ) : ℝ := step n b - step (n+1) b

lemma drop_cont (n : ℕ) : ContinuousOn (drop n) (Ici 0) :=
  (step_cont n).sub (step_cont (n+1))

lemma drop_zero (n : ℕ) : drop n 0 = 0 := by simp [drop,step_zero]

lemma drop_diff (n : ℕ) (hb : 0 < b) :
    HasDerivAt (drop n)
      (2 / b * step (n+1) b -
        (step n b + step (n+1) b + (2*(n : ℝ)+3)/b) * drop n b) b := by
  refine ((step_diff n hb).fun_sub (step_diff (n+1) hb)).congr_deriv ?_
  unfold drop
  push_cast
  ring

lemma drop_nn (n : ℕ) (hb : 0 ≤ b) : 0 ≤ drop n b := by
  suffices -drop n b ≤ 0 from neg_nonpos.mp this
  refine upper_on_ray (f := fun t => -drop n t) (drop_cont n).neg
    (by rw [drop_zero,neg_zero]) ?_ hb
  intro t ht hp
  refine ⟨_,(drop_diff n ht).neg,neg_neg_of_pos ?_⟩
  have a := step_pos n ht
  have c := step_pos (n+1) ht
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg (by positivity) (neg_pos.mp hp)).trans
    (by positivity))

lemma step_decreasing (hb : 0 ≤ b) : Antitone (fun n => step n b) :=
  antitone_nat_of_succ_le (fun n => sub_nonneg.mp (drop_nn n hb))

lemma drop_le (n : ℕ) (hb : 0 ≤ b) : b * drop n b ≤ 1 := by
  refine upper_on_ray (f := fun t => t * drop n t) (continuousOn_id.mul (drop_cont n))
    (by norm_num) ?_ hb
  intro t ht hp
  refine ⟨_,(hasDerivAt_id' t).fun_mul (drop_diff n ht),?_⟩
  have d : 0 < drop n t := pos_of_mul_pos_right (zero_lt_one.trans hp) ht.le
  have p := mul_lt_mul_of_pos_left hp (add_pos (step_pos n ht) (step_pos (n+1) ht))
  have q : step (n+1) t ≤ step n t := step_decreasing ht.le (Nat.le_succ n)
  have e := mul_pos (show 0 < 2*(n : ℝ)+2 by positivity) d
  rw [show (1 : ℝ) * drop n t + t * (2 / t * step (n+1) t -
        (step n t + step (n+1) t + (2*(n : ℝ)+3)/t) * drop n t) =
       2 * step (n+1) t - (step n t + step (n+1) t) * (t * drop n t) -
        (2*(n : ℝ)+2) * drop n t by field_simp; ring]
  linarith only [q,e,p]

lemma drop_antitone (hb : 0 ≤ b) : Antitone (fun n => drop n b) := by
  apply antitone_nat_of_succ_le
  intro n
  apply sub_nonpos.mp
  refine upper_on_ray (f := fun t => drop (n+1) t - drop n t)
    ((drop_cont (n+1)).sub (drop_cont n)) (by simp [drop_zero]) ?_ hb
  intro t ht hp
  refine ⟨_,(drop_diff (n+1) ht).fun_sub (drop_diff n ht),?_⟩
  have v : (0 : ℝ) < 4 / t - (step n t - step (n+2) t) := by
    rw [sub_pos,lt_div_iff₀ ht]
    have a := drop_le n ht.le
    have c := drop_le (n+1) ht.le
    unfold drop at a c
    linarith
  have p := step_pos n ht
  have q := step_pos (n+1) ht
  have g : 0 < step n t + step (n+1) t + (2*(n : ℝ)+3)/t := by positivity
  have a := mul_pos g hp
  have c := mul_nonneg v.le (drop_nn (n+1) ht.le)
  push_cast
  unfold drop at *
  linear_combination a + c

lemma step_log (n : ℕ) (hb : 0 < b) :
    HasDerivAt (step n) (step n b * (1/b - drop n b)) b := by
  refine (step_diff n hb).congr_deriv ?_
  have h := su2BesselI_sub_eq_mul hb.ne' (n+1)
  have p := su2BesselI_pos (n+1) hb
  have q := su2BesselI_pos (n+2) hb
  push_cast at h
  unfold drop step
  rw [div_mul_eq_mul_div,eq_div_iff hb.ne'] at h
  field_simp
  linear_combination su2BesselI (n+1) b * h

lemma step_mono (n : ℕ) : MonotoneOn (step n) (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => step n t * (1/t - drop n t))
    (convex_Ici _) (step_cont _) ?_ ?_
  · intro t ht
    rw [interior_Ici] at ht
    exact (step_log _ ht).hasDerivWithinAt
  intro t ht
  rw [interior_Ici,Set.mem_Ioi] at ht
  refine mul_nonneg (step_nn _ ht.le) (sub_nonneg.mpr ?_)
  rw [le_div_iff₀ ht,mul_comm]
  exact drop_le _ ht.le

lemma quotient_mono (n : ℕ) :
    MonotoneOn (fun t => step n t / step 0 t) (Ioi 0) := by
  let f' (t : ℝ) := step n t / step 0 t * (drop 0 t - drop n t)
  have h (t) (ht : 0 < t) :
      HasDerivAt (fun s => step n s / step 0 s) (f' t) t := by
    have d := step_pos 0 ht
    refine ((step_log n ht).div (step_log 0 ht) d.ne').congr_deriv ?_
    unfold f'
    field_simp
    ring
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ioi _)
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h t (interior_subset ht)).hasDerivWithinAt) ?_
  intro t ht
  have p : 0 < t := interior_subset ht
  exact mul_nonneg (div_nonneg (step_nn n p.le) (step_nn 0 p.le))
    (sub_nonneg.mpr (drop_antitone p.le (Nat.zero_le n)))

end Results.YMSquareBound.Range.Ball
