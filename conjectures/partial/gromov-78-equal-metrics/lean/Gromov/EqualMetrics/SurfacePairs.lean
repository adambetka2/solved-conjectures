module

public import Gromov.EqualMetrics.Hprinciple

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Gromov.Lifting Gromov.Lorentz

namespace Gromov.EqualMetrics

def Gromov78Pairs23 : Prop :=
  (∀ (f₁₀ f₂₀ : R 2 → R 3) (K : Set (R 2)) (ε : ℝ),
    Continuous f₁₀ → Continuous f₂₀ → IsCompact K → 0 < ε →
    ∃ f₁ f₂ : R 2 → R 3, SmoothMap 2 f₁ ∧ SmoothMap 2 f₂ ∧
      Immersion 2 f₁ ∧ Immersion 2 f₂ ∧
      EqualMetric (n := 2) f₁ f₂ ∧
      ∀ x ∈ K, ‖f₁ x - f₁₀ x‖ < ε ∧ ‖f₂ x - f₂₀ x‖ < ε) ∧
  (∀ (f₁₀ f₂₀ : R 2 → R 3) (ε : ℝ),
    Continuous f₁₀ → Continuous f₂₀ →
    (∀ x (i : Fin 2), f₁₀ (x + basisVector i) = f₁₀ x) →
    (∀ x (i : Fin 2), f₂₀ (x + basisVector i) = f₂₀ x) →
    0 < ε →
    ∃ f₁ f₂ : R 2 → R 3, SmoothMap 2 f₁ ∧ SmoothMap 2 f₂ ∧
      (∀ x (i : Fin 2), f₁ (x + basisVector i) = f₁ x) ∧
      (∀ x (i : Fin 2), f₂ (x + basisVector i) = f₂ x) ∧
      Immersion 2 f₁ ∧ Immersion 2 f₂ ∧
      EqualMetric (n := 2) f₁ f₂ ∧
      ∀ x, ‖f₁ x - f₁₀ x‖ < ε ∧ ‖f₂ x - f₂₀ x‖ < ε)

lemma immersion_pair_of_fst {n q : ℕ} {f₁ f₂ : R n → R q}
    (h₁ : Immersion n f₁) (h₂ : SmoothMap n f₂) : Immersion n (pairMap f₁ f₂) := by
  have h1c : ContDiff ℝ ∞ f₁ := smoothMap_rn_iff.mp h₁.1
  have h2c : ContDiff ℝ ∞ f₂ := smoothMap_rn_iff.mp h₂
  have hpc : ContDiff ℝ ∞ (pairMap f₁ f₂) := contDiff_pi.mpr fun r => by
    change ContDiff ℝ ∞ (fun x => if h : r.val < q then f₁ x ⟨r.val, h⟩ else f₂ x ⟨r.val - q, by omega⟩)
    split_ifs with h
    · exact (contDiff_pi.mp h1c) _
    · exact (contDiff_pi.mp h2c) _
  refine ⟨smoothMap_rn_iff.mpr hpc, fun c x _ => ?_⟩
  rw [chart_rn_eq_refl c]
  have hinj : Function.Injective (fderiv ℝ f₁ x) := by
    simpa [localMap, reflChart] using h₁.2 (reflChart n) x trivial
  refine (injective_iff_map_eq_zero _).mpr fun v hv => (injective_iff_map_eq_zero _).mp hinj v ?_
  funext r
  have hp := fderiv_pi (φ := fun s y => pairMap f₁ f₂ y s)
    (fun s => (differentiableAt_pi.mp (hpc.differentiable (by simp) x)) s)
  have hf := fderiv_pi (φ := fun s y => f₁ y s)
    (fun s => (differentiableAt_pi.mp (h1c.differentiable (by simp) x)) s)
  have h1 := congrFun (congrArg (fun L => L v) hp) (Fin.castAdd q r)
  have h2 := congrFun (congrArg (fun L => L v) hf) r
  have hfn : (fun y => pairMap f₁ f₂ y (Fin.castAdd q r)) = fun y => f₁ y r := by
    funext y; simp [pairMap, Fin.is_lt]
  simp only [ContinuousLinearMap.pi_apply] at h1 h2
  rw [h2, ← hfn, ← h1]
  exact congrFun hv (Fin.castAdd q r)

end Gromov.EqualMetrics
end
