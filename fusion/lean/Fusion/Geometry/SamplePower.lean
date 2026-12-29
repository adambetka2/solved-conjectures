module

public import Fusion.Geometry.PowerMargin
public import Fusion.Geometry.CurrentJump

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Transport Diagnostic

namespace Hardware

variable {S : Section} {D : Hardware} {X : CoilLine} {K V k ν I J d b : ℝ} {Y : Type} {O : Diagnostic Y}

theorem sample_policy (hr : D.peakRange S X K V) (hk : k ∈ Ioc 0 K) (hν : 0 ≤ ν)
    (he : O.exactOn X.U) (hi : I ∈ Icc 0 S.I) (hj : 0 ≤ J) (hd : 0 < d)
    (hp : D.sampledPass S X k I J O) : D.sampledCommand S X K V k ν I J d O := by
  obtain ⟨H,C,h₀,hH,hC,hh,ht⟩ := cool_margin hr hk hν hp
  have hc := (current_steps O X.U (X.offset S D.P k) I J d he X.size hi.1 hj hd).1
  refine ⟨H,C,h₀,hH,hC,hh,?_⟩
  intro h hw a ha ζ hζ hₐ N y
  obtain ⟨hu,hg⟩ := hc N y
  refine ⟨hu,?_⟩
  intro x hx i hN
  exact ht h hw a ha ζ hζ hₐ _ _ (hx.1.1 i hN) ((hu.1 i hN).trans hi.2) (hg x hx i hN)

theorem sample_failure (hr : D.peakRange S X K V) (hk : k ∈ Ioc 0 K) (hν : 0 ≤ ν)
    (he : O.exactOn X.U) (hi : I ∈ Icc 0 S.I) (hj : 0 ≤ J) (hd : 0 < d)
    (hp : ¬ D.sampledPass S X k I J O) : D.sampledWitness S X K V k ν I J d O := by
  obtain ⟨G,C,h₀,hG,hC,hh,ht⟩ := heat_margin hr hk hν hp
  have hc := (current_steps O X.U (X.offset S D.P k) I J d he X.size hi.1 hj hd).2
  refine ⟨G,C,h₀,hG,hC,hh,?_⟩
  intro h hw
  obtain ⟨ε,hε,hl⟩ := ht h hw
  obtain ⟨N,y,q,hq,hu⟩ := hc ε hε
  refine ⟨N,y,q,hq,?_⟩
  intro u hs
  obtain ⟨z,hz,i,hN,hb⟩ := hu u hs
  have hx := hq.2.2.2.2 z hz
  exact ⟨z,hz,i,hN,hl _ _ (hx.1.1 i hN) ((hs.1 i hN).trans hi.2)
    (hb.trans (add_le_add_left (le_max_right _ _) _))⟩

theorem sample_exclusion (hr : D.peakRange S X K V) (hk : k ∈ Ioc 0 K) (hν : 0 ≤ ν)
    (hi : I ∈ Icc 0 S.I) (hw : D.sampledWitness S X K V k ν I J d O) :
    ¬D.sampledChoice S X K V k ν I J d O := by
  obtain ⟨G,C,r,hG,hC,hr',ht⟩ := hw
  rintro ⟨H,L,b,hH,hL,hb,hp⟩
  obtain ⟨h,a,hr₀,hb₀,ha,h₁,h₂,he⟩ := collision_scale hG hC hr' hH hL hb
  obtain ⟨N,y,q,hq,hu⟩ := ht h hr₀
  obtain ⟨u,hs,hc⟩ := hp h hb₀ a ha 0 le_rfl (by simpa using h₂) N y
  obtain ⟨z,hz,i,hN,hl⟩ := hu u hs
  have hx := hq.2.2.2.2 z hz
  exact no_overlap hr hk hν (hx.1.1 i hN) ((hs.1 i hN).trans hi.2) hr₀.1 he
    (hl a ha 0 le_rfl (by simpa using h₁)) (hc _ hx i hN)

end Hardware

theorem sampled_power : SampledPowerTarget := by
  intro D S X K V hr k hk ν hν Y O he I hi J d hj hd
  have hu := Hardware.sample_policy hr hk hν he hi hj hd
  have hl := Hardware.sample_failure hr hk hν he hi hj hd
  refine ⟨⟨fun h => by_contra fun hn => Hardware.sample_exclusion hr hk hν hi (hl hn) h,?_⟩,hu,hl⟩
  intro hp
  obtain ⟨H,C,h₀,hH,hC,hh,ht⟩ := hu hp
  exact ⟨H,C,h₀,hH,hC,hh,fun h hw a ha ζ hζ hₐ N y => ⟨_,ht h hw a ha ζ hζ hₐ N y⟩⟩

end Fusion.Geometry
