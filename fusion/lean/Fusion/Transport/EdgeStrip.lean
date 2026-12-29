module

public import Fusion.Transport.InteriorStrip
public import Fusion.Transport.EdgeMass

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island

theorem edge_strip : EdgeStripTarget := by
  rintro R Q Θ hr hq hn S F k θ rfl rfl ha ht hs hm hu hw hp he σ hb H hv hH hc y
  refine (F.closed_focus ha ht hs hb hv hH hc y).trans ?_
  refine (mul_le_mul_of_nonneg_left (edge_envelope ha.1 hm hu hw hp he _ (mul_pos hr hv))
    (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  exact le_of_eq (by ring)

end Fusion.Transport
