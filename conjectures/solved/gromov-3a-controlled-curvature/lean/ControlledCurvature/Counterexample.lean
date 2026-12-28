module

public import ControlledCurvature.JetDescent
public import ControlledCurvature.QuotientAtlas
public import ControlledCurvature.ContactHypersurfaces

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold RealInnerProductSpace InnerProductSpace Matrix
open Filter Topology Set Gromov.Targets

namespace Gromov.Controlled

namespace Obstruction

open Gromov.LocalDecomp.Torus Gromov.LocalDecomp.Decomp75 Gromov.Curved Gromov.CurvedNonlinear
open scoped CoordinateModels

def lifted (f : Source → Eucl 20) : Space → R 20 :=
  coordinates 20 ∘ f ∘ project

lemma lifted_local (f : Source → Eucl 20) (c : Chart 5 Source) :
    inCharts f c (frame 20) = lifted f := by
  rw [inCharts,inverse_chart]
  rfl

theorem lifted_smooth {f : Source → Eucl 20} (hf : Smooth 5 20 f) :
    ContDiff ℝ ∞ (lifted f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let c : Chart 5 Source := ⟨localLift x,⟨x,rfl⟩⟩
  have hx : x ∈ c.val.target := Metric.mem_ball_self (by norm_num : (0:ℝ) < 1/2)
  have he : domain f c (frame 20) = c.val.target := by
    ext y
    exact ⟨fun hy => hy.1,fun hy => ⟨hy,mem_univ _⟩⟩
  have hh := hf.2 c (frame 20)
  rw [lifted_local,he] at hh
  exact hh.contDiffAt (c.val.open_target.mem_nhds hx)

lemma lifted_descends (f : Source → Eucl 20) : Descends (lifted f) := by
  intro n
  funext x
  simp only [lifted,Function.comp_apply,project_motion]

theorem lifted_layers {f : Source → Eucl 20} (hf : Smooth 5 20 f)
    (hs : FreeLayers sourceMetric (standard 20) f) (x : Space) :
    ∃ k, Layers contactMetric (orientation (lifted f)) k x := by
  obtain ⟨c,d,hc,_,k,hh⟩ := hs (project x)
  rw [eq_frame d,lifted_local] at hh
  have he : project (c.val (project x)) = project x := by
    have he := c.val.left_inv hc
    rw [inverse_chart c] at he
    exact he
  obtain ⟨n,hn⟩ := project_eq.mp he
  refine ⟨k,?_⟩
  have hl : Layers contactMetric (orientation (lifted f)) k (c.val (project x)) :=
    layers_of_freeLayers (F := lifted f) (h := fun _ => flatMetric 20)
      (Eventually.of_forall fun _ h => orientation_nonzero h) hh
  exact hn ▸ layers_motion n ((lifted_descends f).nonzero (lifted_smooth hf) n) hl

theorem no_free_layers {f : Source → Eucl 20} (hf : Smooth 5 20 f) :
    ¬ FreeLayers sourceMetric (standard 20) f := by
  intro hs
  have hl := lifted_layers hf hs
  obtain ⟨_,h0⟩ := hl 0
  obtain ⟨x,hx⟩ := layers_nonzero h0
  obtain ⟨y,hy⟩ := (lifted_descends f).opposite (lifted_smooth hf) x
  have hc := orientation_continuous (lifted_smooth hf)
  rcases lt_or_gt_of_ne hx with hn|hp
  · exact no_sign_change hc hl (show 0 < orientation (lifted f) y by linarith) hn
  exact no_sign_change hc hl hp (show orientation (lifted f) y < 0 by linarith)

theorem no_subfree_map {f : Source → Eucl 20} (hf : Smooth 5 20 f) :
    ¬ Subfree sourceMetric (standard 20) f :=
  fun hs => no_free_layers hf hs.freeLayers

theorem zero_short : StrictlyShort sourceMetric (standard 20) (fun _ => 0) := by
  constructor
  · refine ⟨continuous_const,?_⟩
    intro c d
    change ContDiffOn ℝ ∞ (fun _ : Space => d.val 0) _
    exact contDiffOn_const
  intro c x hx v hv
  have he : pullback (standard 20) (fun _ : Source => 0) c x = 0 := by
    ext i j
    simp [pullback,induced,inCharts,Function.comp_def,contract]
  rw [he,show contract 0 v v = 0 by simp [contract]]
  exact metric_positive x v hv

theorem no_approximation (C : ℝ) :
    ¬ Approximation sourceMetric (standard 20) (fun _ => 0) C := by
  rintro ⟨F,hF,_⟩
  obtain ⟨hi,_,hs⟩ := hF 1 one_pos
  exact no_subfree_map hi.1 (hs (by decide))

end Obstruction

open Obstruction
open scoped CoordinateModels

theorem counterexample (C : ℝ) : ¬ Case3A 5 20 C := by
  intro h
  exact no_approximation C (h Source (Eucl 20) sourceMetric (standard 20)
    source_riemannian (standard_metric 20) (standard_distance 20) _ zero_short)

theorem not_conjecture (Δ : ℕ → ℕ → ℝ) : ¬ Conjecture3A Δ :=
  fun h => counterexample _ (h 5 20 (by decide))

theorem no_limiting_statement : ¬ LimitingStatement := by
  rintro ⟨Δ,_,h⟩
  exact not_conjecture Δ h

theorem no_numerical_statement : ¬ NumericalStatement := by
  rintro ⟨Δ,_,h⟩
  exact not_conjecture Δ h

end Gromov.Controlled
end
