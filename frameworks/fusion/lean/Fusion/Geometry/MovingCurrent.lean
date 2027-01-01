module

public import Fusion.Geometry.PowerMargin

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Transport

namespace Hardware

variable {S : Section} {D : Hardware} {X : CoilLine} {K V k ν I J d b : ℝ} {Y : Type} {O : Diagnostic Y}

theorem static_choice (hν : 0 ≤ ν) (hc : D.movingChoice S X K V k ν I O) :
    D.boundedPeak S X K V k I O := by
  obtain ⟨H,C,h₀,hH,hC,hh,ht⟩ := hc
  refine ⟨H,C,h₀,hH,hC,hh,?_⟩
  intro h hw a ha hₐ
  obtain ⟨π,hπ,hu⟩ := ht h hw a ha 0 le_rfl (by simpa using hₐ)
  refine ⟨π,hπ,?_⟩
  intro ξ hξ y hy c F hf
  exact hu ξ hξ y hy c F (still_driven hν le_rfl hf).1

theorem clear_current : D.currentPass S X k I O ↔
    D.clears S X k (I-O.ambiguity (X.offset S D.P k) X.U) := by
  simp only [currentPass, Diagnostic.threshold, clears, lt_sub_iff_add_lt, le_sub_iff_add_le]

end Hardware

theorem moving_current : MovingChoiceTarget := by
  intro D S X K V hr k hk ν hν Y O he I hi
  obtain ⟨hlim,hgood,hbad⟩ := focal_sensing.2 O X.U (X.offset S D.P k) I X.size hi.1 he
  have hc : D.currentPass S X k I O → D.movingCommand S X K V k ν I O := by
    intro hp
    obtain ⟨H,C,h₀,hH,hC,hh,ht⟩ := Hardware.cool_margin hr hk hν (Hardware.clear_current.mp hp)
    refine ⟨H,C,h₀,hH,hC,hh,?_⟩
    intro h hw a ha ζ hζ hₐ
    refine ⟨fun y => (hlim y).le,?_⟩
    intro ξ hξ y hy
    exact ht h hw a ha ζ hζ hₐ ξ _ hξ ((hlim y).le.trans hi.2) (hgood ξ hξ y hy)
  refine ⟨⟨fun h => (critical_current D S X K V hr k hk O he I hi).1.mp
      (Hardware.static_choice hν h),?_⟩,hc,?_⟩
  · intro hp
    obtain ⟨H,C,h₀,hH,hC,hh,ht⟩ := hc hp
    exact ⟨H,C,h₀,hH,hC,hh,fun h hw a ha ζ hζ hₐ => ⟨_,ht h hw a ha ζ hζ hₐ⟩⟩
  intro hp
  obtain ⟨G,C,h₀,hG,hC,hh,ht⟩ := Hardware.heat_margin hr hk hν
    (Hardware.clear_current.not.mp hp)
  obtain ⟨y,hy⟩ := hbad
  refine ⟨G,C,h₀,hG,hC,hh,y,?_⟩
  intro u hu
  obtain ⟨ξ,hξ,he',hz⟩ := hy u hu
  refine ⟨ξ,hξ,he',?_⟩
  intro h hw
  obtain ⟨ε,hε,hd⟩ := ht h hw
  exact hd ξ u hξ (hu.trans hi.2) (hz.trans (le_add_of_nonneg_right hε.le))

end Fusion.Geometry
