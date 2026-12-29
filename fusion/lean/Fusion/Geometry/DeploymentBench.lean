module

public import Fusion.Geometry.WindowHardware

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open MeasureTheory CellTest Strip Pilot Deployment

theorem deployment_bench : DeploymentBenchTarget := by
  constructor
  · intro R p hR
    obtain ⟨H,hr,hp,hh⟩ := Bench.available R p hR
    exact ⟨H,hr,hp,hh,qualified_drive H⟩
  intro H E hh he
  refine ⟨Hardware.bent_cell H.clearance.1 he.1.2.2.1 he.1.2.2.2,?_⟩
  intro c hc
  let T : Rig := ⟨H.device,H.station,H.K,8,E,c⟩
  have ht : eligible T := ready_bench hh he hc
  refine ⟨ht,?_⟩
  intro β hβ F μ r hl hg hx
  have hb : 0 < β := by linarith only [hβ.1]
  refine ((reception T ht.1).2 F β (β/10000) hb (by positivity)).2.2 μ r (1/16000)
    hl hg (by norm_num) hx ?_
  have hq : T.c.Q = H.R := (Hardware.bend_sizing hc).2.1
  rw [hq,show (β/10000)/β=1/10000 by field_simp]
  change 1/16000+H.device.labelError 8/(2*H.R) ≤ 1/10000
  have hp := H.span
  rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith only [H.leg_ratios.2.1,hp]

end Fusion.Geometry
