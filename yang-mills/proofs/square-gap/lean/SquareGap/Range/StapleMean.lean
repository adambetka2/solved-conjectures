module

public import SquareGap.Range.ReferencePins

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

variable {a b C : ℝ} {u : SU2} {K : SU2 → ℝ} {T : Fun (Fin 2)}

lemma weight_pos (b : ℝ) (x y : SU2) : 0 < density b x y :=
  div_pos (Real.exp_pos _) (Sheet.single_pos _)

lemma linkRow_pos (a b : ℝ) (u y : SU2) :
    0 < linkRow a b u (fun _ _ => 1) y := by
  simp only [linkRow,one_mul]
  have h (x) := mul_pos (weight_pos b y x) (weight_pos a u x)
  rw [integral_pos_iff_support_of_nonneg (fun x => (h x).le)
    (ci ((Sheet.density_fixed b y).mul (Sheet.density_fixed a u)))]
  have he : Function.support (fun x => density b y x * density a u x) = Set.univ :=
    Set.eq_univ_of_forall (fun x => (h x).ne')
  rw [he,measure_univ]
  exact one_pos

def regression (a b : ℝ) (u : SU2) (f : Obs) : Obs :=
  ⟨fun y => linkRow a b u (fun x _ => f x) y / linkRow a b u (fun _ _ => 1) y,
    (linkRow_cont a b u (F := fun x _ => f x) (f.continuous.comp continuous_fst)).div
      (linkRow_cont a b u (F := fun _ _ => 1) continuous_const)
      (fun y => (linkRow_pos _ _ _ y).ne')⟩

lemma regression_id (a b : ℝ) (u : SU2) (f : Obs) (y : SU2) :
    linkRow a b u (fun x _ => f x) y =
      regression a b u f y * linkRow a b u (fun _ _ => 1) y :=
  (div_mul_cancel₀ _ (linkRow_pos _ _ _ _).ne').symm

lemma regression_zero (a b : ℝ) (u : SU2) (f : Obs) (y : SU2) :
    (∫ x, (f x - regression a b u f y) * density b y x * density a u x ∂su2Haar) = 0 := by
  have hc := (Sheet.density_fixed b y).mul (Sheet.density_fixed a u)
  have he := regression_id a b u f y
  simp only [linkRow,one_mul,mul_assoc] at he
  simp only [mul_assoc,sub_mul]
  rw [integral_sub,integral_const_mul,he,sub_self]
  · exact ci (f.continuous.mul hc)
  · exact ci (continuous_const.mul hc)

lemma joint_regression (a b : ℝ) (u : SU2) (K : SU2 → ℝ) (f g : Obs) :
    jointTest a b u K (fun x y => f x * g y) =
      jointTest a b u K (fun _ y => regression a b u f y * g y) := by
  unfold jointTest
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  apply congrArg (· * K y)
  have h := regression_id a b u f y
  unfold linkRow at *
  simp_rw [one_mul] at h
  simp_rw [mul_comm _ (g y),mul_assoc,integral_const_mul]
  simp_rw [mul_assoc] at h
  rw [h]

lemma regression_moments (h : JointLaw T (fun w => w 0) (fun w => w 1) C a b u K)
    (f : Obs) :
    let g := regression a b u f
    gibbsExpect T (fun w => f (w 0)) = gibbsExpect T (fun w => g (w 1)) ∧
    gibbsExpect T (fun w => f (w 0) * g (w 1)) = gibbsExpect T (fun w => g (w 1)^2) := by
  intro g
  have e (k : Obs) : gibbsExpect T (fun w => f (w 0) * k (w 1)) =
      gibbsExpect T (fun w => g (w 1) * k (w 1)) := by
    rw [h (fun x y => f x * k y) ((f.continuous.comp continuous_fst).mul
      (k.continuous.comp continuous_snd)),h (fun _ y => g y * k y)
      ((g.continuous.mul k.continuous).comp continuous_snd),joint_regression]
  exact ⟨by simpa using e 1,by simpa only [sq] using e g⟩

end Results.YMSquareBound.Range.Ball
