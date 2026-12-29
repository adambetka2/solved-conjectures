module

public import Fusion.Geometry.OpticalMeter
public import Fusion.Geometry.OpticalFocus

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

theorem fold_rig : FoldRigTarget := by
  refine ⟨Bench.available,?_⟩
  intro O
  refine ⟨O.focus_mem,?_⟩
  intro j hj
  refine ⟨Optic.assembled hj,?_⟩
  intro c hc
  have hr := Optic.ready hj hc
  obtain ⟨_,_,_,_,_,_,hd,he⟩ := Optic.geometry hc
  exact ⟨hr,fun _ => Optic.covered hj hc,hd,he,Optic.inverse_slope hc,
    Optic.model hj hc,Optic.profiles hc,Optic.accurate hr⟩

end Fusion.Geometry
