module

public import SquareGap.Range.PinnedProduct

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

variable {f : SU2 → ℝ} {K : SU2 → SU2 → ℝ} {c : SU2}

lemma column_cont (b : ℝ) (x : SU2) : Continuous (fun u => density b u x) :=
  (Sheet.density_cont b).comp (continuous_id'.prodMk continuous_const)

lemma smear_cont (b : ℝ) (hk : Continuous (fun u => K u c)) :
    Continuous (fun u => smear b K u c) :=
  cp ((Sheet.density_cont b).mul (hk.comp continuous_snd))

lemma move_average (b : ℝ) (hf : Continuous f) (hk : Continuous (fun u => K u c)) :
    (∫ y, Sheet.average b f y * K y c ∂su2Haar) =
      ∫ x, f x * smear b K x c ∂su2Haar := by
  have hc : Continuous (fun p : SU2 × SU2 => f p.2 * density b p.1 p.2 * K p.1 c) :=
    ((hf.comp continuous_snd).mul (Sheet.density_cont b)).mul (hk.comp continuous_fst)
  unfold Sheet.average smear
  simp_rw [← integral_mul_const,← integral_const_mul]
  rw [integral_integral_swap (ci hc)]
  exact integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y =>
    by simp only [Sheet.density_symm b y x,mul_assoc]))

lemma triple_average (r s t : ℝ) (c : SU2) (hf : Continuous f) :
    Sheet.average t (Sheet.average s (Sheet.average r f)) c =
      ∫ y, f y * tripleDensity r s t y c ∂su2Haar := by
  conv_lhs => unfold Sheet.average
  simp_rw [Sheet.density_symm t c]
  exact (move_average s (step_average_cont r hf) (K := density t) (column_cont t c)).trans
    (move_average r hf (K := smear s (density t)) (smear_cont s (K := density t) (column_cont t c)))

lemma staple_cont (i : Fin 4) : Continuous (staple i) := by
  fin_cases i <;> unfold staple <;> fun_prop

lemma staple_off (i : Fin 4) (U : Fin 4 → SU2) (u : SU2) :
    staple i (Function.update U i u) = staple i U := by
  fin_cases i <;> simp [staple,Function.update]

lemma pin_staple (r : Fin 4 → ℝ) (d : Fin 4 → SU2)
    {i j k l : Fin 4} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) (hf : Continuous f) :
    pinAvg r d (fun U => f (staple i U)) =
      ∫ y, f y * tripleDensity (r j) (r k) (r l) y (staple i d) ∂su2Haar := by
  let J (U : Fin 4 → SU2) := Function.update U j (d j)
  let K (U : Fin 4 → SU2) := Function.update U k (d k)
  have hc : Continuous J := (YMMassGap.WeakCoupling.LoopAction.continuous_update j).comp
    (continuous_id'.prodMk continuous_const)
  have hd : Continuous K := (YMMassGap.WeakCoupling.LoopAction.continuous_update k).comp
    (continuous_id'.prodMk continuous_const)
  have fr (U : Fin 4 → SU2) : Sheet.Frame (fun u => staple i (J (Function.update U k u))) := by
    simp_rw [J,Function.update_comm jk.symm]
    exact Sheet.staple_frame _ _ _ ik
  have fl (U : Fin 4 → SU2) :
      Sheet.Frame (fun u => staple i (J (K (Function.update U l u)))) := by
    simp_rw [J,K,Function.update_comm kl.symm,Function.update_comm jl.symm]
    exact Sheet.staple_frame _ _ _ il
  have done (U : Fin 4 → SU2) : staple i (J (K (Function.update U l (d l)))) = staple i d := by
    have e : Function.update (J (K (Function.update U l (d l)))) i (d i) = d := by
      funext a
      have all : a = i ∨ a ∈ univ.erase i := by simp; tauto
      rw [erase_three ij ik il jk jl kl] at all
      simp only [mem_insert,mem_singleton] at all
      rcases all with rfl|rfl|rfl|rfl <;> simp [J,K,jk.symm,jl.symm,kl.symm,ij.symm,ik.symm,il.symm]
    exact (staple_off i _ (d i)).symm.trans (congrArg (staple i) e)
  rw [pinAvg_frame r d j (staple_cont i) (fun U => Sheet.staple_frame U i j ij) hf]
  refine (pinAvg_frame r d k (W := fun U => staple i (J U))
    ((staple_cont i).comp hc) fr (step_average_cont _ hf)).trans ?_
  refine (pinAvg_frame r d l (W := fun U => staple i (J (K U)))
    ((staple_cont i).comp (hc.comp hd)) fl
    (step_average_cont _ (step_average_cont _ hf))).trans ?_
  simp_rw [done,pinAvg_const]
  exact triple_average _ _ _ _ hf

end Results.YMSquareBound.Range.Ball
