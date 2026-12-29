module

public import Fusion.Geometry.SettingPrice
public import Fusion.Geometry.WidthOptimum

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

theorem alignment : AlignmentTarget := by
  intro A
  refine ⟨A.physical_match,A.secant_nonneg,?_⟩
  intro r hr
  obtain ⟨j,hj,h⟩ := A.balance_exists hr
  exact ⟨fun J => ⟨A.price_bounds hr J,fun t => ⟨A.reading hr J t,A.shared hr J t⟩⟩,
    j,hj,fun _ => Mount.balance_unique hr hj,h,Mount.all_choices hr hj⟩

end Fusion.Geometry
