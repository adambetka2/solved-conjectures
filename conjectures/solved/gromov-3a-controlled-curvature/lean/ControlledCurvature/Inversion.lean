module

public import ControlledCurvature.MetricWindows
public import ControlledCurvature.Counterexample
public import Gromov.CurvedNonlinear.InfinitesimalInversion

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

open Gromov.Curved Gromov.CurvedNonlinear Obstruction
open scoped CoordinateModels

theorem standard_pseudo (q : ℕ) : Gromov.Curved.PseudoMetric (standard q) := by
  refine ⟨(standard_metric q).1,?_⟩
  intro c x _ u hu
  exact dotProduct_self_eq_zero.mp ((flat_contract u u).symm.trans (hu u))

theorem inversion_without_subfreedom :
    ∃ U : Set (Source → Eucl 20),
      Generic 5 20 U ∧ Inverts 5 (standard 20) U ∧
      CurvedLocallyOpen 5 20 (standard 20) U ∧ CurvedLifts 5 20 (standard 20) U ∧
      (∀ f ∈ U, ¬ FreeLayers sourceMetric (standard 20) f) ∧
      (∀ δ : ℝ, 0 < δ →
        ∃ f ∈ U, Approximates f (fun _ => 0) (δ/2) ∧
          ∃ u : Gromov.Targets.Window 5 Source, ∀ g : Tensors 5 Source, SmoothTensor g →
            Gromov.Targets.Close u (pullback (standard 20) f) g →
            ∃ f' ∈ U, IsometricImmersion g (standard 20) f' ∧
              Approximates f' (fun _ => 0) δ) := by
  obtain ⟨U,hg,hi,ho,hl⟩ := nonlinear42 (n := 5) (q := 20) (by decide) (by decide)
    Source (Eucl 20) (standard 20) (standard_pseudo 20)
  exact ⟨U,hg,hi,ho,hl,fun f hf => no_free_layers (hg.1 f hf),
    fun _ hd => near_metric hg ho zero_short.1 hd⟩

end Gromov.Controlled
end
