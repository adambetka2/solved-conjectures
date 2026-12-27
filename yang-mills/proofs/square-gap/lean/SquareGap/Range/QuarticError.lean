module

public import SquareGap.Range.CharacterField
public import SquareGap.Range.ConditionalTilt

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

namespace Results.YMSquareBound.Range
namespace Direction

variable {l H c z x n : ℝ}

lemma exp_delta (hx : x ≤ 3/400) : (Real.exp x - 1)^2 ≤ (101/100 : ℝ)^2 * x^2 := by
  rw [← mul_pow]
  rcases le_total 0 x with h|h
  · have a := Real.exp_bound_div_one_sub_of_interval h (show x < 1 by linarith)
    rw [le_div_iff₀ (by linarith : 0 < 1-x)] at a
    have d := sub_nonneg.mpr (Real.one_le_exp_iff.mpr h)
    apply pow_le_pow_left₀ d _ 2
    apply le_of_mul_le_mul_right _ (show 0 < 1-x by linarith)
    linarith only [a,mul_le_mul_of_nonneg_right hx h,h]
  · have a := Real.exp_le_one_iff.mpr h
    rw [← neg_sq (Real.exp x - 1),← neg_sq (101/100*x)]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) _

def margin (l : ℝ) : ℝ := 9/16 * (1-l)/(1+l)

lemma fourth (hl : 0 ≤ l) (hl1 : l ≤ 1) (hH : 0 ≤ H) (hH' : H ≤ 1/100)
    (lo : 2 * (l*H) * z^2 ≤ 3/4*H - x) (hi : 3/4*H - x ≤ 2*H*z^2) :
    (Real.exp x - 1)^2 ≤ ((101/100)^2 * H^2) *
      ((5/16 + margin l) + 1/4 * chebyshevU 4 z) := by
  have ht : x ≤ 3/400 := by linarith [show 0 ≤ 2*(l*H)*z^2 by positivity]
  refine (exp_delta ht).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have e : (3/4 * H - 2*H*z^2)^2 = H^2 * (5/16 + 1/4 * chebyshevU 4 z) := by
    norm_num [chebyshevU]
    ring
  have d : 3*z^2 - 4*(1+l)*(z^2)^2 ≤ 9/16 / (1+l) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (3 - 8*(1+l)*z^2)]
  rcases le_total x 0 with h|h
  · have a := pow_le_pow_left₀ (neg_nonneg.mpr h) (show -x ≤ -(3/4 * H - 2*H*z^2) by linarith) 2
    rw [neg_sq,neg_sq,e] at a
    have m : 0 ≤ margin l := div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hl1)) (by positivity)
    linarith only [a,mul_nonneg (sq_nonneg H) m]
  · have a := pow_le_pow_left₀ h (show x ≤ 3/4*H - 2*(l*H)*z^2 by linarith) 2
    have f := mul_le_mul_of_nonneg_left d (mul_nonneg (sq_nonneg H) (sub_nonneg.mpr hl1))
    rw [show margin l = (1-l) * (9/16 / (1+l)) by unfold margin; ring]
    linarith only [a,f,e]

lemma square_mean {V : Fin 4 → ℝ} (w : SU2) (f : SU2 → ℝ) (hf : Continuous f)
    (ht : √(qnormSq V) ≤ 73/20)
    (hl : 0 ≤ l) (hl1 : l ≤ 1) (hH : 0 ≤ H) (hH' : H ≤ 1/100)
    (hn : (101/100 : ℝ)^2 * ((5/16 + margin l) + 1/4 * (5/24)) ≤ n^2)
    (approx : ∀ u : SU2, 2 * (l*H) * qdot u.1 w.1 ^2 ≤ 3/4*H - f u ∧
      3/4*H - f u ≤ 2*H*qdot u.1 w.1 ^2) :
    su2Expect V (fun u => (Real.exp (f u) - 1)^2) ≤ (n * H)^2 := by
  let a := (101/100 : ℝ)^2 * H^2
  let g := fun u : SU2 => chebyshevU 4 (qdot u.1 w.1)
  have cg : Continuous g := (chebyshevU_continuous _).comp (continuous_qdot_su2 w.1)
  have cg' : Continuous (fun u => (1/4 : ℝ) * g u) := continuous_const.mul cg
  refine (su2Expect_mono_cont V _ (fun u => a * ((5/16 + margin l) + 1/4*g u)) (by fun_prop)
    (continuous_const.mul (continuous_const.add cg')) fun u =>
    fourth hl hl1 hH hH' (approx u).1 (approx u).2).trans ?_
  rw [su2Expect_const_mul_all,su2Expect_add_cont _ _ _ continuous_const cg',su2Expect_const_all,
    su2Expect_const_mul_all]
  have s : su2Expect V g ≤ 5/24 := Ball.source V w ht
  calc
    _ ≤ a * ((5/16 + margin l) + 1/4 * (5/24)) := by unfold a; gcongr
    _ ≤ _ := by unfold a; linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg H)]

end Direction

end Results.YMSquareBound.Range
