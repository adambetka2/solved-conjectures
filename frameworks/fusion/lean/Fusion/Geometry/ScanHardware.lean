module

public import Fusion.Geometry.PlateScan
public import Fusion.Geometry.MovingFlow
public import Fusion.Geometry.PooledImage

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open Hardware

theorem scan_rig : ScanRigTarget := by
  intro D S X K V l hr hl hp aMax hmax W
  refine ⟨⟨D.P.span,D.depth,(D.coefficient_pos S).le,hmax,hl,hr.1.1,
    D.P.width.trans_le hr.2.2.2.2.1⟩,?_⟩
  intro k hk ξ u hξ hu a ha h G C κ hG hC hκ E
  have hb := narrow_fit hr.1 ha
  have hs := CoilLine.state hr.2.2.2.1 hξ
  obtain ⟨c,hc⟩ := bent_cell hb hs hu
  obtain ⟨hx,hy,hm,hw,_⟩ := bend_sizing hc
  have hT : (Rig.mk (D.narrow a ha) S K V E c).ready :=
    ⟨hb,hr.2.1,hr.2.2.1,rfl,hk,rfl,hs,hu,hc⟩
  have hp' : (D.narrow a ha).sheltered S X K l := hp
  exact ⟨c,hT,hx,hy,(Rig.guide hT).le,hc.1.trans_le h,
    fun _ hz => pad_position hp' hk hξ hu hc hz,hm.ge,hw.ge⟩

end Fusion.Geometry
