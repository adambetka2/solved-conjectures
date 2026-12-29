module

public import Fusion.Geometry.AdverseFrame

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open Imaging Probe

theorem registered_scan : RegisteredScanTarget := by
  intro B
  obtain ⟨C,b₀,hc⟩ := comparison_box B
  obtain ⟨δ,D,hδ,hδ',hD,hu⟩ := adaptive_probe B
  refine ⟨C,b₀,δ,D,hc.positive,hc.high,hδ,hδ',hD,?_⟩
  intro T E hr hb hd ht hf
  refine ⟨fun ω _ => nominal_schedule hr hb hd ω,
    fun _ _ ha _ _ he hj => schedule_report hr ha he hj,
    fun _ _ hs => adverse_image hc hr hb hd ht hf hs,?_⟩
  intro hm ω hw
  obtain ⟨A,ha⟩ := nominal_schedule hr hb hd ω
  refine ⟨⟨visit T E δ D A,played_history hr hd (reference_mimics hr hd ha) δ D⟩,?_⟩
  intro q n hq
  exact (hu E T.c T.E.B.k T.E.θ ω hd hb hm hf hw).2 (samples T E δ D q) n
    (fun i hi => recorded_query (hq i hi))

end Fusion.Geometry
