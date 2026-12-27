module

public import SquareGap.Range.ActionPowers
public import SquareGap.Range.CharacterField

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

open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.WeakCoupling.LoopAction
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap Results.YMSU2PlaquetteDobrushin
open YMMassGap.Opposite.Field YMMassGap.ScaleAnomaly YMMassGap.Strings
open Sheet (dot)

lemma second_positive {b : ℝ} (hb : 0 < b) : 0 < su2WilsonRatio b 2 := by
  rw [Ball.step_mul 1 hb.le,Ball.first_coeff]
  exact mul_pos (Sheet.mean_pos hb) (Ball.step_pos 1 hb)

lemma dot_square (b : ℝ) (x y : SU2) :
    (∫ u, dot u y ^ 2 * Sheet.density b x u ∂su2Haar) =
      su2WilsonRatio b 2 * dot x y ^ 2 + (1 - su2WilsonRatio b 2) / 4 := by
  have t : (∫ u, chebyshevU 2 (dot u y) * Sheet.density b x u ∂su2Haar) =
      su2WilsonRatio b 2 * chebyshevU 2 (dot x y) := by
    simp only [Sheet.density,← mul_div_assoc,integral_div,Ball.char_mean,
      su2WilsonRatio,Ball.constant_coeff,div_mul_eq_div_div]
    ring
  have e (r : ℝ) : chebyshevU 2 r = 4*r^2-1 := by simp [chebyshevU]; ring
  simp_rw [e,sub_mul,one_mul,mul_assoc (4:ℝ)] at t
  rw [integral_sub,integral_const_mul,Sheet.density_integral] at t
  · linarith
  · exact ci (continuous_const.mul (((Ball.dot_fun y).pow 2).mul (Sheet.density_fixed b x)))
  exact ci (Sheet.density_fixed b x)

lemma projection_square (b : ℝ) (x : SU2) (z : Fin 4 → ℝ) :
    (∫ u, qdot u.1 z ^ 2 * Sheet.density b x u ∂su2Haar) =
      su2WilsonRatio b 2 * qdot x.1 z ^ 2 +
        (1 - su2WilsonRatio b 2) / 4 * qnormSq z := by
  obtain ⟨y,h⟩ := exists_dir z
  have l (u : SU2) : qdot u.1 z ^ 2 = qnormSq z * dot u y ^ 2 := by
    have e : qdot u.1 z = √(qnormSq z) * dot u y := by
      conv_lhs => rw [h]
      unfold Sheet.dot qdot
      ring
    rw [e,mul_pow,Real.sq_sqrt (qnormSq_nonneg _)]
  simp_rw [l,mul_assoc (qnormSq z),integral_const_mul,dot_square]
  ring

lemma dot_product (b : ℝ) (x y z : SU2) :
    (∫ u, dot u y * dot u z * Sheet.density b x u ∂su2Haar) =
      su2WilsonRatio b 2 * (dot x y * dot x z) +
        (1 - su2WilsonRatio b 2) * (dot y z / 4) := by
  let w := fun i => y.1 i + z.1 i
  have a (u : SU2) : qdot u.1 w ^ 2 =
      dot u y ^ 2 + dot u z ^ 2 + 2 * (dot u y * dot u z) := by
    have t : qdot u.1 w = dot u y + dot u z := by unfold Sheet.dot qdot w; ring
    rw [t]
    ring
  have c : qnormSq w = 2 + 2 * dot y z := by
    calc
      _ = qnormSq y.1 + qnormSq z.1 + 2 * dot y z := by unfold qnormSq Sheet.dot qdot w; ring
      _ = _ := by rw [qnormSq_su2,qnormSq_su2]; ring
  have t := projection_square b x w
  simp_rw [a,c,add_mul,mul_assoc (2:ℝ)] at t
  have k (v : SU2) :
      Continuous (fun u => dot u v ^ 2 * Sheet.density b x u) :=
    ((Ball.dot_fun v).pow 2).mul (Sheet.density_fixed b x)
  rw [integral_add,integral_add,integral_const_mul,dot_square,dot_square] at t
  · linarith
  · exact ci (k y)
  · exact ci (k z)
  · exact ci ((k y).add (k z))
  exact ci (continuous_const.mul (((Ball.dot_fun y).mul (Ball.dot_fun z)).mul (Sheet.density_fixed b x)))

lemma dot_haar (y z : SU2) : (∫ u, dot u y * dot u z ∂su2Haar) = dot y z / 4 := by
  simpa only [Sheet.density,Sheet.single_zero,zero_mul,Real.exp_zero,div_one,mul_one,
    Ball.at_zero 1,zero_add,sub_zero,one_mul] using dot_product 0 1 y z

end Results.YMSquareBound.Range.Cubic
