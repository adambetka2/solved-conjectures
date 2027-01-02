module

public import Fusion.Geometry.WindowCommand

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open MeasureTheory CellTest Strip Pilot Deployment

theorem finite_pilot : FinitePilotTarget := by
  intro T ht β hβ
  refine ⟨signal_range ht,?_,?_,fun _ hj => fixed_failure ht hβ hj⟩
  · intro u hu
    exact ⟨nominal_shot ht hβ u,fun _ hv hc => shot_exists ht hβ hv hc,
      fun _ _ hs => record_bounds ht hβ hu hs⟩
  intro ω hω
  obtain ⟨p,hp,_⟩ := nominal_shot ht hβ ω
  refine ⟨⟨right p.μ p.r,_,p,hp,by norm_num⟩,?_⟩
  intro y hy
  obtain ⟨ha,hb,hc⟩ := pilot_drive ht hβ hω hy
  exact ⟨ha,hb,fun _ _ hs => production ht hβ hb hc hs⟩

end Fusion.Geometry
