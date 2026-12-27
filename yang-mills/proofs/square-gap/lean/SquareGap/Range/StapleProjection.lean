module

public import SquareGap.Range.LawComparison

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

variable {S : Fun (Fin 4)} {F G : State S}
variable {r : Fin 4 → ℝ} {d : Fin 4 → SU2} {b : ℝ} {i : Fin 4}

lemma single_obs (hF : F ∈ free S {i}) :
    ∃ f : Obs, ∀ U, F.un U = f (U i) := by
  refine ⟨⟨fun u => F.un (Function.update 1 i u),
    F.un.continuous.comp (YMMassGap.WeakCoupling.LoopAction.continuous_update_right i 1)⟩,?_⟩
  intro U
  let A : Fun (Fin 4) := ⟨fun V => F.un (Function.update V i (U i)),
    F.un.continuous.comp ((YMMassGap.WeakCoupling.LoopAction.continuous_update i).comp
      (continuous_id'.prodMk continuous_const))⟩
  have ha (j : Fin 4) (V : Fin 4 → SU2) (u : SU2) : A (Function.update V j u) = A V := by
    change F.un (Function.update (Function.update V j u) i (U i)) = F.un (Function.update V i (U i))
    by_cases hj : j = i
    · subst j; rw [Function.update_idem]
    rw [Function.update_comm hj]
    exact hF j (by simp [hj]) _ _
  have hx := constant_of_indep (G := A) ha U 1
  change F.un (Function.update U i (U i)) = _ at hx
  rw [Function.update_eq_self] at hx
  exact hx

lemma regression_project (h : Interacts S r d b (fun U => U i) (staple i))
    (f : Obs) (hf : ∀ U, F.un U = f (U i))
    (hg : ∀ U, G.un U = regression (r i) b (d i) f (staple i U)) :
    (layers S).P (others i) (liftMap S F) = liftMap S G := by
  apply proj_eq
  · intro j hj U u
    simp [others] at hj
    subst j
    rw [hg,hg,staple_off]
  intro W hw
  have w : Free W.un i := hw i (by simp [others])
  have hc : Continuous (fun U => (F-G).un U * W.un U * density b (staple i U) (U i)) :=
    ((F-G).un.continuous.mul W.un.continuous).mul
      ((Sheet.density_cont b).comp ((staple_cont i).prodMk (continuous_apply i)))
  rw [form_apply,h.expect,pinAvg_step r d i hc]
  have hz (U : Fin 4 → SU2) : Sheet.average (r i) (fun u =>
      (F-G).un (Function.update U i u) * W.un (Function.update U i u) *
        density b (staple i (Function.update U i u)) (Function.update U i u i)) (d i) = 0 := by
    change (∫ u, ((F.un (Function.update U i u) - G.un (Function.update U i u)) *
      W.un (Function.update U i u) * density b (staple i (Function.update U i u))
        (Function.update U i u i)) * density (r i) (d i) u ∂su2Haar) = 0
    simp only [hf,hg,w U,Function.update_self,staple_off]
    simp_rw [mul_right_comm _ (W.un U) _,integral_mul_const,regression_zero,zero_mul]
  simp_rw [hz,pinAvg_const,mul_zero]

end Results.YMSquareBound.Range.Ball
