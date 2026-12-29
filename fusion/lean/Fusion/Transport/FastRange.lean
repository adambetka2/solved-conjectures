module

public import Fusion.Transport.EndpointCost

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Set Classical

variable {S : Cell} {F G : Flux S} {k θ β e ω β' e' ω' Ω Θ K d : ℝ} {E : Set ℝ}

theorem rapid_difference (p : Rapid S k θ Θ Ω K β d) (p' : Rapid S k θ Θ Ω K β' d)
    (ht : F.turns k θ e β ω Ω) (ht' : G.turns k θ e' β' ω' Ω)
    (he : MeasurableSet E) (ho : OrdConnected E) :
    ∃ a b, |F.onLabels E-G.onLabels E| ≤ 6*(envelope S k a d+envelope S k b d) := by
  obtain ⟨a,b,h⟩ := bracket_exists (S.R*S.Q) ho
  obtain ⟨hl,hu⟩ := p.cuts ht he h
  obtain ⟨hl',hu'⟩ := p'.cuts ht' he h
  exact ⟨a,b,abs_le.mpr ⟨by linarith only [hl,hu'],by linarith only [hl',hu]⟩⟩

theorem resolved_cut : ResolvedCutTarget := by
  intro S F G k θ Θ Ω K e β ω e' β' ω' d ha hu hm hf hg hd hh hb hb' E he hc
  have ho := (abs_nonneg _).trans hf.2.2.1
  obtain ⟨a,b,h⟩ := rapid_difference ⟨ha,hu,ho,hm,hd,hh,hb⟩ ⟨ha,hu,ho,hm,hd,hh,hb'⟩ hf hg he hc
  dsimp only
  refine ⟨⟨a,b,h⟩,?_,?_,?_⟩
  · intro hm' hl q r hq hh' hr' hw'
    linarith only [h,fold_envelope ha.1 hm' hl hq hh' a hd hr' hw',
      fold_envelope ha.1 hm' hl hq hh' b hd hr' hw']
  · intro u hw' hu' hx
    refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add (transverse_envelope ha.1 hw' hu' hx a hd)
      (transverse_envelope ha.1 hw' hu' hx b hd)) (by norm_num : (0:ℝ) ≤ 6)).trans_eq ?_)
    ring
  · intro hm' hl hw' hp hx
    refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add (edge_envelope ha.1 hm' hl hw' hp hx a hd)
      (edge_envelope ha.1 hm' hl hw' hp hx b hd)) (by norm_num : (0:ℝ) ≤ 6)).trans_eq ?_)
    ring

theorem fast_range : FastRangeTarget := by
  intro R Q Θ Ω K hr _ ht ho _
  refine ⟨streamLimit R Q Θ Ω K,limit_pos hr ht ho K,?_⟩
  rintro S F G k θ d e β ω e' β' ω' rfl rfl hm ha hu hd hw hf hg hb hb' E he hc
  have hh : d ≤ S.diameterSq := by
    unfold Cell.diameterSq
    linarith only [hw,sq_nonneg (S.R-S.Q),mul_pos S.span S.depth]
  exact (resolved_cut S F G k θ Θ Ω K e β ω e' β' ω' d ha hu hm hf hg hd hh
    (scale_of_limit ht ho hd hh hb) (scale_of_limit ht ho hd hh hb') E he hc).2

end Fusion.Transport
