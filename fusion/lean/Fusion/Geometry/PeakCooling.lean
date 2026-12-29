module

public import Fusion.Geometry.CoolingFloor

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open Strip

theorem peak_power : PeakPowerTarget := by
  intro B m₀ hm
  obtain ⟨C,hp,hc⟩ := positive_gain B
  refine ⟨floorRate B C,charge B m₀,onset B,floorRate_pos B hp,charge_pos _ _,onset_one B,?_⟩
  intro T hr ha β ω hb hw
  have hβ := zero_lt_one.trans_le ((onset_one B).trans hb)
  obtain ⟨F,_,hF,_⟩ := Rig.physical_record hr abs_one hβ.le ω
  refine ⟨⟨F,hF⟩,?_⟩
  intro G hG ε hε
  obtain ⟨⟨μ,hμ⟩,he,_⟩ := (reception T hr).2 G β (β*ε) hβ (mul_nonneg hβ.le hε)
  refine ⟨⟨μ,resistor T,he μ hμ⟩,?_⟩
  intro ν g hg
  have h : heating B m₀ T β ω ε G ν g :=
    ⟨ha,hm,hb,Rig.turning hr abs_one hβ.le hw hG,hg⟩
  exact h.result hp hc

end Fusion.Geometry
