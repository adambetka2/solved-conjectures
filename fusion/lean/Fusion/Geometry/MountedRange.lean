module

public import Fusion.Geometry.MountRange

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

theorem readback_rig : ReadbackRigTarget := by
  intro O j c A _ hc hm
  obtain ⟨hw,hl,_⟩ := Optic.pitch_data hc hm
  exact ⟨hw,hl,Optic.pivot_interval hc hm,fun _ => Optic.allowed_range hc hm,
    Optic.contrast hc hm⟩

end Fusion.Geometry
