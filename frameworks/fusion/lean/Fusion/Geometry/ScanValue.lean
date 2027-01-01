module

public import Fusion.Geometry.RiskFloor
public import Fusion.Geometry.RiskCeiling

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open Imaging Probe

theorem scan_risk : ScanRiskTarget := by
  intro B N hN
  obtain ⟨C,b₀,δ,D,hC,hb,hδ,hδ',hD,hs⟩ := registered_scan B
  obtain ⟨hl,hu⟩ := floor_positive B hC
  obtain ⟨hk,he⟩ := ceiling_valid hN hD
  refine ⟨floorFactor B C,ceilingFactor N D,δ,D,ceilingLevel N D,max b₀ (clearing B C),
    hl,hu,hk,hδ,hδ',hD,he,lt_max_of_lt_left hb,?_⟩
  intro T E hr hc hd hn
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn.1
  obtain ⟨hx,hm,ho,ha⟩ := hs T E hr hc hd h₁ hn.2.2.2.1
  have hh := error_small hd hn hN hD
  specialize ha hh
  have ht := stopping hd hn
  refine ⟨?_,hh,ha,ht,?_⟩
  · intro ω hw
    obtain ⟨A,hA⟩ := hx ω hw
    exact ⟨A,hm ω A (reference_mimics hr hd hA)⟩
  intro I hI
  have hf := obstruction_floor hd C hI hx hm (ho _ _ (automatic_split hd hn hC h₂))
  have hg := achieves_cap hd hn hN hD hh ha hI
  have hp := price_pos hd hn
  have hz : 0 ≤ cap E I (ceilingFactor N D*price T.c E) :=
    le_max_of_le_right (le_min hd.2.1 (mul_nonneg (zero_le_one.trans hk) hp.le))
  obtain ⟨n,hs'⟩ := ht
  have hv := prefix_action hd hI hs' hg hz
  have hw : BddBelow (feasible T E I) := ⟨0,fun _ h => h.1⟩
  have hj : value T E I ≤ cap E I (ceilingFactor N D*price T.c E) := csInf_le hw hv
  refine ⟨hf,hj,hv,hg,?_,?_⟩
  · intro h
    exact le_antisymm (hj.trans (max_le le_rfl ((min_le_right _ _).trans h)))
      ((le_max_left _ _).trans hf)
  intro h
  exact le_antisymm (hj.trans (max_le (sub_le_self _ hI) (min_le_left _ _)))
    ((le_max_of_le_right (le_min le_rfl h)).trans hf)

end Fusion.Geometry
