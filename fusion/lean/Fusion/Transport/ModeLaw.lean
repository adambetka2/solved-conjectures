module

public import Fusion.Transport.ModeGain

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Geometry Angular

theorem fold_signal : FoldSignalTarget := by
  intro B m₀ hm
  obtain ⟨C,hc,h₁,h₂⟩ := weights B
  obtain ⟨A,hA,hv⟩ := rough_wave B 1 zero_le_one
  let u := Angular.cutoff B m₀ C
  let d := meanFloor B/8
  have hd : 0 < d := div_pos (meanFloor_pos B) (by norm_num)
  obtain ⟨hu,hu',_⟩ := cutoff_range B hm hc
  obtain ⟨hδ,hδ',_⟩ := tolerance_range B hm hc hu hd
  refine ⟨u^2,tolerance B m₀ C u d,d,d/2,max (slopeCost B m₀ C/u) A,
    pow_pos hu _,pow_le_one₀ hu.le hu',hδ,hδ',hd,by positivity,lt_max_of_lt_right hA,?_⟩
  intro S k θ z P hb hl hs hz hp
  have ht : ModeControl B S k m₀ C :=
    ⟨flat_track hb hm hl hs hz.width,h₁ S k θ hb (hm.trans_le hl) hs,
      h₂ S k θ hb (hm.trans_le hl) hs⟩
  exact ⟨ht.select hb hc hl hs hz hp,fun _ h => ht.respond hb hc hu hu' hd hp h
    (fun F d v p t => hv S F k θ d v p t hb)⟩

end Fusion.Transport
