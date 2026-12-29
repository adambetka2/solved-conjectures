module

public import Fusion.Geometry.PhysicalTrace

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open CellTest MeasureTheory Optic

theorem plate_temperature : PlateTemperatureTarget := by
  intro O
  refine ⟨O.uniform_grade,fun j hj => ⟨?_,?_,?_⟩⟩
  · intro y hy
    have hh := plate_limits hj hy
    exact ⟨hh.1,by linarith only [hh.2,O.H.span]⟩
  · intro x hx
    exact ⟨(foot_trim hj x).1,foot_exact hj hx,fun y hy => foot_unique hj hx hy⟩
  intro c hc ζ V F hv hs μ hμ ε g _ hg y hy
  have ht := F.moving_total hs
  have ho := abs_le.mp (O.plate_missed j y ht)
  have he := abs_le.mp (plate_trace hj hc hμ hg hy)
  have hr := abs_le.mp (reference_shift hj hc hv hs hy)
  rw [physicalError,Flux.hingeCost,abs_le]
  unfold residualRate at hr
  constructor <;> linarith only [ho.1,ho.2,he.1,he.2,hr.1,hr.2]

end Fusion.Geometry
