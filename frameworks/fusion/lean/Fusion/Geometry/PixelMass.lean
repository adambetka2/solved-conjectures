module

public import Fusion.Geometry.PlateScan
public import Fusion.Transport.LabelMoment

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open MeasureTheory

variable {W : ScanRange} {n : ℕ}

theorem Pixels.total (p : Pixels n) {α : Type} [MeasurableSpace α] (μ : FiniteMeasure α)
    {x : α → ℝ} (hx : Measurable x) : (∑ i, p.tally μ x i) = load μ := by
  have hm := p.legal.comp hx
  change (∑ i, (μ : Measure α).real ((p.code ∘ x) ⁻¹' {i})) = (μ : Measure α).real univ
  simpa only [Finset.coe_univ,preimage_univ] using
    sum_measureReal_preimage_singleton (μ := (μ : Measure α)) (f := p.code ∘ x) Finset.univ
      (fun i _ => hm (measurableSet_singleton i))

theorem Query.record_unit (Z : Query W n) {β ω : ℝ} {F : Flux Z.T.c} {P : Camera Z.T.c}
    (hf : Z.T.runs Z.e β ω F) (hp : Z.T.exactCamera F P) :
    Readout.unit (Z.record F P) := by
  have hx {σ : ℝ} {μ : Landing Z.T.c} (h : Z.T.exactFace σ F μ) :
      load μ = load (oriented F.plus F.minus σ) := by
    simp [load,Measure.real,← h.1.1,Measure.map_apply measurable_fst MeasurableSet.univ]
  refine ⟨fun _ => ⟨measureReal_nonneg,measureReal_nonneg,measureReal_nonneg,measureReal_nonneg⟩,?_⟩
  have ht := Flux.moving_total hf
  dsimp only [record]
  rw [Pixels.total _ _ measurable_snd,Pixels.total _ _ measurable_snd,
    Pixels.total _ _ measurable_subtypeVal,Pixels.total _ _ measurable_subtypeVal,
    hx hp.2.2.1,hx hp.2.2.2]
  norm_num [oriented]
  simpa [Flux.total,Flux.escape,add_assoc] using ht

end Fusion.Geometry
