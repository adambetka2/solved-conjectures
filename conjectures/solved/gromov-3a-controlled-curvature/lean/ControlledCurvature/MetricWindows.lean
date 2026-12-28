module

public import ControlledCurvature.FlatMetrics
public import Gromov.Cover

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

open Gromov.Curved Gromov.CurvedNonlinear
open scoped CoordinateModels

variable {m q : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (R m) X]

def chartWindow (c : Cover m X) (F : X → Eucl q) (k : ℕ) {δ : ℝ} (hd : 0 < δ) :
    Gromov.Curved.Window m q F where
  order := k
  src := c.chart
  dst := fun _ => frame q
  K := c.L
  compact := c.large
  localFinite := c.localFinite
  source := c.inside
  target := fun _ _ _ => mem_univ _
  eps := fun _ => δ / (‖(coordinates q).symm.toContinuousLinearMap‖ + 1)
  pos := fun _ => by positivity

lemma value_le_jet (k : ℕ) (u v : R m → R q) (x : R m) :
    ‖u x - v x‖ ≤ ‖jet k u x - jet k v x‖ := by
  refine le_trans ?_ (norm_le_pi_norm (jet k u x - jet k v x) 0)
  change _ ≤ ‖iteratedFDeriv ℝ 0 u x - iteratedFDeriv ℝ 0 v x‖
  simpa only [sub_apply,iteratedFDeriv_zero_apply,
    Fin.prod_univ_zero,mul_one] using
    (iteratedFDeriv ℝ 0 u x - iteratedFDeriv ℝ 0 v x).le_opNorm 0

lemma chartWindow_dist (c : Cover m X) (k : ℕ) {δ : ℝ} (hd : 0 < δ)
    {F G : X → Eucl q} (h : Gromov.Curved.Close (chartWindow c F k hd) G) (p : X) :
    dist (G p) (F p) < δ := by
  obtain ⟨i,hi⟩ := c.covers p
  have hp := interior_subset (c.nested i (interior_subset hi))
  have hs := c.inside i hp
  let A := (coordinates q).symm.toContinuousLinearMap
  have he : ‖coordinates q (F p) - coordinates q (G p)‖ < δ / (‖A‖ + 1) := by
    have H := (value_le_jet k (inCharts F (c.chart i) (frame q))
      (inCharts G (c.chart i) (frame q)) ((c.chart i).val p)).trans_lt (h i p hp).2
    simp only [inCharts,Function.comp_apply,(c.chart i).val.left_inv hs] at H
    exact H
  rw [dist_comm,dist_eq_norm]
  calc
    _ = ‖A (coordinates q (F p) - coordinates q (G p))‖ := by
      simp [A,← map_sub]
    _ ≤ ‖A‖ * ‖coordinates q (F p) - coordinates q (G p)‖ := A.le_opNorm _
    _ ≤ ‖coordinates q (F p) - coordinates q (G p)‖ * (‖A‖ + 1) := by
      nlinarith [norm_nonneg (coordinates q (F p) - coordinates q (G p))]
    _ < δ := (lt_div_iff₀ (by positivity)).mp he

theorem near_metric [Nonempty X] [T2Space X] [SecondCountableTopology X]
    {U : Set (X → Eucl q)} (hg : Generic m q U) (ho : CurvedLocallyOpen m q (standard q) U)
    {f₀ : X → Eucl q} (hf : Smooth m q f₀) {δ : ℝ} (hd : 0 < δ) :
    ∃ f ∈ U, Approximates f f₀ (δ/2) ∧
      ∃ u : Gromov.Targets.Window m X, ∀ g : Tensors m X, SmoothTensor g →
        Gromov.Targets.Close u (pullback (standard q) f) g →
        ∃ f' ∈ U, IsometricImmersion g (standard q) f' ∧ Approximates f' f₀ δ := by
  obtain ⟨c⟩ := Cover.exists_cover m X
  have hh : 0 < δ/2 := by positivity
  obtain ⟨f,hm,hc⟩ := hg.2.2 f₀ hf (chartWindow c f₀ 2 hh)
  obtain ⟨u,hu⟩ := ho f hm (chartWindow c f 2 hh)
  refine ⟨f,hm,?_,u,?_⟩
  · intro p
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (chartWindow_dist c 2 hh hc p).le
  intro g hs he
  obtain ⟨f',hm',hc',hi⟩ := hu g hs he
  refine ⟨f',hm',⟨hg.1 f' hm',hi⟩,?_⟩
  intro p
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  linarith [dist_triangle (f' p) (f p) (f₀ p),chartWindow_dist c 2 hh hc p,
    chartWindow_dist c 2 hh hc' p]

end Gromov.Controlled
end
