module

public import SquareGap.Range.SliceAction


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
attribute [local instance] piHaar_isProbabilityMeasure

def rest (b : ℝ) (S : Finset Rim) (p : Half × Half) :=
  exp (b * ∑ i ∈ S, across i p)

def halfWeight (b : ℝ) (X : Half) := exp (b * halfAction X)

lemma rest_cont (b : ℝ) (S : Finset Rim) : Continuous (rest b S) :=
  (continuous_const.mul (continuous_finsetSum S fun i _ => across_cont i)).rexp

lemma half_weight_cont (b : ℝ) : Continuous (halfWeight b) :=
  (continuous_const.mul half_cont).rexp

lemma rest_pos {b : ℝ} (hb : 0 ≤ b) (S : Finset Rim) :
    Ball.Positive (piHaar Slab) (rest b S) := by
  induction S using Finset.induction_on with
  | empty => rw [show rest b ∅ = fun _ => 1 by funext; simp [rest]]; exact Ball.unit_pos
  | insert i S hi ih =>
    have e : rest b (insert i S) = fun p => rest b S p * exp (b * across i p) := by
      funext p
      rw [rest,rest,sum_insert hi,mul_add,exp_add,mul_comm]
    rw [e]
    exact ih.exp_pair (rest_cont _ _) (along_cont _) hb

lemma rest_symm (b : ℝ) (S : Finset Rim) (p : Half × Half) :
    rest b S p.swap = rest b S p := by
  unfold rest
  congr 2
  exact sum_congr rfl fun _ _ => Sheet.dot_symm _ _

def turnWeight (b s : ℝ) (p : Half × Half) :=
  halfWeight b p.1 * halfWeight b p.2 * rest b (univ.erase mark) p *
    Sheet.density s (along mark p.1) (along mark p.2)

lemma reflect_scale (b s : ℝ) (p : Half × Half) :
    magnetic b (glued p) * Ball.change b s (face marked (glued p)) =
    Sheet.single b * turnWeight b s p := by
  unfold magnetic Ball.change turnWeight halfWeight rest
  rw [at_mark,split_action, ← add_sum_erase univ (fun i => across i p) (mem_univ mark)]
  unfold across Ball.pair Sheet.density
  rw [Sheet.dot_symm (along mark p.2)]
  have := Sheet.single_pos s
  field_simp
  rw [mul_comm (exp _) (Sheet.single b)]
  simp only [mul_assoc,← Real.exp_add]
  ring_nf

lemma reflect_full (b : ℝ) (p : Half × Half) :
    magnetic b (glued p) = Sheet.single b * turnWeight b b p := by
  simpa only [Ball.change,div_self (Sheet.single_pos _).ne',sub_self,zero_mul,exp_zero,mul_one]
    using reflect_scale b b p

lemma mean_shift {b s : ℝ} (hs : 0 ≤ s) (hb : s ≤ b) :
    probMean b (fun U => Ball.change b s (face marked U)) ≤ 1 := by
  have cmp : (∫ p, turnWeight b s p ∂pairLaw) ≤ ∫ p, turnWeight b b p ∂pairLaw :=
    (rest_pos (hs.trans hb) _).compare (rest_cont _ _) (rest_symm _ _) (along_cont _)
      (half_weight_cont _) hs hb
  have h : Continuous (fun X => magnetic b X * Ball.change b s (face marked X)) :=
    (magnetic_cont _).mul (continuous_const.mul (continuous_const.mul (face_cont _)).rexp)
  rw [prob_change,partition,reflection h (by
    intro g X; simp only [magnetic,spAction_gaugeAct,face_gauge]),
    reflection (magnetic_cont b) (by intro g X; rw [magnetic,magnetic,spAction_gaugeAct])]
  simp_rw [reflect_scale b s,reflect_full b,integral_const_mul]
  exact mul_le_mul_of_nonneg_left cmp (Sheet.single_pos b).le

lemma marked_mean {b : ℝ} (hb : 0 < b) : su2Mean b ≤ probMean b (face marked) := by
  rw [← prob_integral]
  refine Ball.mean_of_radius hb (face_cont _) ?_
  intro s hs
  rw [prob_integral]
  exact mean_shift hs.1 hs.2

end Results.YMSquareBound.Range.Cubic
