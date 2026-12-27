module

public import SquareGap.Range.AggregateTest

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

variable {E : Type} [Fintype E] {F : (E → SU2) → ℝ} {f : SU2 → ℝ}

def pinField (r : E → ℝ) (d : E → SU2) (U : E → SU2) :=
  ∏ i, density (r i) (d i) (U i)

def pinAvg (r : E → ℝ) (d : E → SU2) (F : (E → SU2) → ℝ) :=
  ∫ U, F U * pinField r d U ∂piHaar E

lemma field_cont (r : E → ℝ) (d : E → SU2) : Continuous (pinField r d) :=
  continuous_finsetProd _ fun i _ => (Sheet.density_fixed _ _).comp (continuous_apply i)

lemma pinAvg_const (r : E → ℝ) (d : E → SU2) (c : ℝ) :
    pinAvg r d (fun _ => c) = c := by
  unfold pinAvg pinField piHaar
  rw [integral_const_mul, integral_fintype_prod_eq_prod (fun i => density (r i) (d i))]
  simp only [Sheet.density_integral,prod_const_one,mul_one]

variable [DecidableEq E]

lemma pinField_update (r : E → ℝ) (d U : E → SU2) (e : E) (u : SU2) :
    pinField r d (Function.update U e u) =
      density (r e) (d e) u * ∏ j ∈ univ.erase e, density (r j) (d j) (U j) := by
  rw [pinField,← mul_prod_erase _ _ (mem_univ e),Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

lemma pinAvg_step (r : E → ℝ) (d : E → SU2) (e : E) (hf : Continuous F) :
    pinAvg r d F = pinAvg r d (fun U =>
      Sheet.average (r e) (fun u => F (Function.update U e u)) (d e)) := by
  let G (U : E → SU2) := Sheet.average (r e) (fun u => F (Function.update U e u)) (d e)
  have hc : Continuous G :=
    cp ((hf.comp (YMMassGap.WeakCoupling.LoopAction.continuous_update e)).mul
      ((Sheet.density_fixed _ _).comp continuous_snd))
  change pinAvg r d F = pinAvg r d G
  unfold pinAvg
  refine (integral_split e ⟨_,hf.mul (field_cont r d)⟩).trans
    (Eq.trans ?_ (integral_split e ⟨_,hc.mul (field_cont r d)⟩).symm)
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  change (∫ u, F (Function.update U e u) * pinField r d (Function.update U e u) ∂su2Haar) =
    ∫ u, G (Function.update U e u) * pinField r d (Function.update U e u) ∂su2Haar
  unfold G Sheet.average
  simp_rw [pinField_update,Function.update_idem,← mul_assoc,integral_mul_const,
    integral_const_mul,Sheet.density_integral,mul_one]

lemma step_average_cont (b : ℝ) (hf : Continuous f) : Continuous (Sheet.average b f) :=
  cp ((hf.comp continuous_snd).mul (Sheet.density_cont b))

lemma pinAvg_frame (r : E → ℝ) (d : E → SU2) (e : E)
    {W : (E → SU2) → SU2} (hw : Continuous W)
    (fr : ∀ U, Sheet.Frame (fun u => W (Function.update U e u))) (hf : Continuous f) :
    pinAvg r d (fun U => f (W U)) =
      pinAvg r d (fun U => Sheet.average (r e) f (W (Function.update U e (d e)))) := by
  refine (pinAvg_step r d e (F := fun U => f (W U)) (hf.comp hw)).trans ?_
  congr 1
  funext U
  have a := (fr U).haar (fun u => f u * density (r e) (W (Function.update U e (d e))) u)
  have eq (u : SU2) : density (r e) (W (Function.update U e (d e))) (W (Function.update U e u)) =
      density (r e) (d e) u := by
    unfold density
    rw [(fr U).rigid u (d e)]
  simp_rw [eq] at a
  exact a

end Results.YMSquareBound.Range.Ball
