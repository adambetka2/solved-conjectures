module

public import SquareGap.Range.CharacterTest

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

open YMMassGap.QuantumRigidity.WassersteinSU2BesselPush YMMassGap.Compensation
open Sheet (dot)

lemma dot_refl (x : SU2) : dot x x = 1 := by
  rw [Sheet.dot_trace,mul_inv_cancel]
  rfl

lemma dot_fun (x : SU2) : Continuous (fun g => dot g x) :=
  Sheet.dot_cont.comp (continuous_id.prodMk continuous_const)

lemma angular {F : ℝ → ℝ} (h : Continuous F) (x : SU2) :
    (∫ g, F (dot g x) ∂su2Haar) = su2WeylIntegral F := by
  simp_rw [Sheet.dot_trace]
  rw [integral_su2Haar_mul_right x⁻¹ (fun z => F (SU2.normTrace z))]
  change (∫ g : SU2, F (g.1 0) ∂su2Haar) = _
  rw [su2Haar_weyl_class_integral h]
  unfold su2WeylIntegral
  simp_rw [mul_comm (F _)]

def tangent (i : Fin 3) (g x : SU2) : ℝ := dot (imagUnit i * g) x

lemma tangent_fun (i : Fin 3) (x : SU2) :
    Continuous (fun g => tangent i g x) := (dot_fun x).comp (continuous_const.mul continuous_id)

lemma derivative_dot (i : Fin 3) (g x : SU2) (t : ℝ) :
    HasDerivAt (fun s => dot (rotPath i s * g) x) (tangent i (rotPath i t * g) x) t := by
  simp only [tangent,Sheet.dot,qdot_rotPath_mul,qdot_imagUnit_rotPath_mul]
  refine (((Real.hasDerivAt_cos t).mul_const _).add
    ((Real.hasDerivAt_sin t).mul_const _)).congr_deriv ?_
  ring

lemma derivative_tangent (i : Fin 3) (g x : SU2) (t : ℝ) :
    HasDerivAt (fun s => tangent i (rotPath i s * g) x) (-dot (rotPath i t * g) x) t := by
  simp only [tangent,Sheet.dot,qdot_rotPath_mul,qdot_imagUnit_rotPath_mul]
  refine (((Real.hasDerivAt_cos t).mul_const _).sub
    ((Real.hasDerivAt_sin t).mul_const _)).congr_deriv ?_
  ring

lemma tangent_sum (g x y : SU2) :
    ∑ i, tangent i g x * tangent i g y = dot x y - dot g x * dot g y := by
  have a := su2_parseval g (x.1 + y.1)
  have b := su2_parseval g x.1
  have c := su2_parseval g y.1
  have f (u : SU2) : qdot u.1 (x.1 + y.1) = dot u x + dot u y := by
    simp only [Sheet.dot,qdot,Pi.add_apply]
    ring
  have e : qnormSq (x.1 + y.1) = qnormSq x.1 + qnormSq y.1 + 2 * dot x y := by
    simp only [qnormSq,Sheet.dot,qdot,Pi.add_apply]
    ring
  simp_rw [f,e] at a
  rw [Fin.sum_univ_three] at a b c ⊢
  unfold tangent Sheet.dot at *
  linear_combination a / 2 - b / 2 - c / 2

lemma tangent_ibp (i : Fin 3) {f d : SU2 → ℝ} (hf : Continuous f) (hd : Continuous d)
    (der : ∀ t g, HasDerivAt (fun s => f (rotPath i s * g)) (d (rotPath i t * g)) t) :
    ∫ g, d g ∂su2Haar = 0 := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hd.continuousOn
  have e : rotPath i 0 = 1 := by
    apply Subtype.ext
    funext k
    fin_cases k <;> simp [rotPath] <;> rfl
  have eq : su2LeftDeriv i f = d := by
    funext g
    unfold su2LeftDeriv
    rw [(der 0 g).deriv,e,one_mul]
  rw [← eq]
  exact su2_haar_ibp i f (fun t g => d (rotPath i t * g)) hf
    (fun _ => (hd.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    der (fun _ _ => hM _ (Set.mem_univ _))

lemma angular_ibp (x y : SU2) {F G D E : ℝ → ℝ}
    (hd : Continuous D) (he : Continuous E)
    (df : ∀ t, HasDerivAt F (D t) t) (dg : ∀ t, HasDerivAt G (E t) t) :
    (∫ g, D (dot g x) * G (dot g y) * (dot x y - dot g x * dot g y) +
      F (dot g x) * (E (dot g y) * (1 - dot g y ^ 2) - 3 * dot g y * G (dot g y))
        ∂su2Haar) = 0 := by
  let L (i : Fin 3) (g : SU2) :=
    (D (dot g x) * tangent i g x * G (dot g y) +
      F (dot g x) * (E (dot g y) * tangent i g y)) * tangent i g y +
    F (dot g x) * G (dot g y) * (-dot g y)
  have f : Continuous F := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
  have h : Continuous G := continuous_iff_continuousAt.mpr fun t => (dg t).continuousAt
  have cf := f.comp (dot_fun x)
  have ch := h.comp (dot_fun y)
  have cl (i) : Continuous (L i) :=
    ((((hd.comp (dot_fun x)).mul (tangent_fun i x) |>.mul ch).add
      (cf.mul ((he.comp (dot_fun y)).mul (tangent_fun i y)))).mul
      (tangent_fun i y)).add ((cf.mul ch).mul (dot_fun y).neg)
  have hz (i) : ∫ g, L i g ∂su2Haar = 0 := by
    refine tangent_ibp i ((cf.mul ch).mul (tangent_fun i y)) (cl i) ?_
    intro t g
    exact (((df _).comp t (derivative_dot i g x t)).mul
      ((dg _).comp t (derivative_dot i g y t))).mul (derivative_tangent i g y t)
  have eq (g : SU2) :
      D (dot g x) * G (dot g y) * (dot x y - dot g x * dot g y) +
        F (dot g x) * (E (dot g y) * (1 - dot g y ^ 2) - 3 * dot g y * G (dot g y)) =
        ∑ i, L i g := by
    have a := tangent_sum g x y
    have b := tangent_sum g y y
    rw [dot_refl,← pow_two] at b
    rw [← a,← b,Fin.sum_univ_three,Fin.sum_univ_three,Fin.sum_univ_three]
    unfold L
    ring
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ => fin_int (cl i))]
  simp only [hz,sum_const_zero]

end Results.YMSquareBound.Range.Ball
