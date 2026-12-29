module

public import Fusion.Geometry.BenchImage

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

namespace Bench

variable {H : Bench} {B : Magnet} {c : Cell} {F G : Flux c}
  {v w : Flow c} {q r : H.meter.Counts}

theorem reads (hb : H.setting B) (hc : H.matched B c)
    (hf : H.report B v F q) (hg : H.report B w G r) :
    F.reading G (H.signal q r) (3*H.R^2/2000) := by
  obtain ⟨P,hP⟩ := camera_report hb hf.2
  obtain ⟨P',hP'⟩ := camera_report hb hg.2
  have ha : H.meter.A = H.device.P.R * H.device.C.Q := sq H.R
  have hh := ((camera_cost H.device H.station H.K 8 H.leg_fit H.leg_ratios.1 c hc.2.1 hc.2.2.1
    F (F.moving_total hf.1)).2 H.meter ha P true q hP).2 G (G.moving_total hg.1) P' true r hP'
  have hu : H.meter.allowance ≤ 3*H.R^2/2000 := (H.precision 999).mpr (by decide)
  refine ⟨by positivity,hh.2.trans ?_⟩
  simp only [Camera.charge,ite_true,add_zero]
  linarith

theorem decide_pair (hh : H.ready) (hb : H.setting B) (hc : H.matched B c)
    (hf : H.report B v F q) (hg : H.report B w G r) :
    H.decisions B.k v w (H.signal q r) := by
  have hx : c.R = H.R := hc.2.1
  obtain ⟨ha,hr,hk⟩ := placement hh hb hc
  have hd := reads hb hc hf hg
  rw [←hx] at hd
  obtain ⟨hl,hu⟩ := drift_decision c B.k H.θ v w F G _ ha hr hf.1 hg.1 hd
  obtain ⟨hl',hu'⟩ := voltage_decision c B.k H.θ v w F G _ ha hr hk hf.1 hg.1 hd
  rw [hx] at hl hu hl' hu'
  exact ⟨hl,fun ω hω => hu ω (ω/5) hω le_rfl,hl',
    fun ω hω hp hm hv hw => hu' ω (ω/5) hω le_rfl hv hw hp hm⟩

end Bench

theorem reversal_bench : BenchTarget := by
  refine ⟨Bench.available,?_⟩
  intro H hh
  refine ⟨H.clearance,H.precision,?_⟩
  intro B hb
  refine ⟨Hardware.bent_cell H.design.1 hb.2.2.1 hb.2.2.2,fun _ ht σ _ => H.measurement hb ht σ,?_⟩
  intro c hc
  obtain ⟨ha,hr,hk⟩ := Bench.placement hh hb hc
  exact ⟨ha,hr,hk,Bench.has_image hb hc,fun _ _ => Bench.continuous_outcome hh hb hc,
    fun _ _ _ _ _ _ hf hg => ⟨Bench.reads hb hc hf hg, Bench.decide_pair hh hb hc hf hg⟩⟩

end Fusion.Geometry
