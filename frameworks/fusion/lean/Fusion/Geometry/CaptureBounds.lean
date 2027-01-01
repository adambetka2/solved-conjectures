module

public import Fusion.Geometry.CaptureSides

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open MeasureTheory CellTest Flight

theorem plate_capture : PlateCaptureTarget := by
  intro c k θ ha d hd v hv M hm hi hc F hf
  obtain ⟨_,hp⟩ := hf _ (Margins.primary_smooth hm d)
  obtain ⟨hg,hs⟩ := hf _ (M.flank_smooth c d)
  have ht := F.moving_total hf
  have hn : 0 ≤ ∫ z, moving k θ v (M.primary d) z ∂(F.heat : Measure (Rect c)) :=
    integral_nonneg fun z => (capture_motion ha hd hm hc hv z).1
  have hu := integral_mono hg (F.weighted_integrable.const_mul (M.fee c d k))
    fun z => (capture_motion ha hd hm hc hv z).2
  rw [integral_const_mul] at hu
  have hl : backLoss F d.e ≤ M.back := by
    linarith only [hn,hp,ht,Margins.primary_feed hm hi,Margins.primary_output hm F d]
  have hw : crossLoss F d.e ≤ M.side c d k F.weighted := by
    refine (Margins.flank_output hm F d).trans (hs.le.trans ?_)
    exact add_le_add (Margins.flank_feed hm hi) hu
  refine ⟨hl,hw,?_⟩
  suffices 1-F.leader d.e = backLoss F d.e+crossLoss F d.e from
    this.le.trans (add_le_add hl hw)
  unfold Flux.total Flux.escape at ht
  by_cases he : d.e = 1 <;> simp only [Flux.leader,backLoss,crossLoss,he,ite_false,ite_true,
    Flux.escape] <;> linarith only [ht]

end Fusion.Geometry
