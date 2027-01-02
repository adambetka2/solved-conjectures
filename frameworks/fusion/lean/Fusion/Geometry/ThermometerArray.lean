module

public import Fusion.Geometry.ArraySensitivity

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open Optic

theorem thermometer : ThermometerTarget := by
  refine ⟨thermal_pair.1,?_⟩
  intro R Ω α hr hΩ ha
  obtain ⟨L,U,K,β₀,w₀,hl,hu,hk,hb,hw,h⟩ := thermal_pair.2 R Ω α hr hΩ ha
  refine ⟨L/4,4*U,K,β₀,w₀,by positivity,by positivity,hk,hb,hw,?_⟩
  intro O β γ r e
  have hh := h O β γ r e
  have ht := e.pose
  rw [← e.span] at ht
  have hs : 0 < O.scattering β :=
    div_pos (ha.1.trans_le e.depth) (sqrt_pos.mpr (zero_lt_one.trans_le (hb.trans e.speed)))
  exact ⟨pair_weaken hl hu hs hh,array_sensitivity hl hu hs e.radius ht hh⟩

end Fusion.Geometry
