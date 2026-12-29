module

public import Fusion.Geometry.CameraPower

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Transport

theorem label_reading : LabelReadingTarget := by
  refine ⟨ProbeClass.quadratic,?_⟩
  intro D S K V h hp c hx hy F hF J ha P l q hq p s
  have he := Camera.pooled_image h hp hx hy ha hq.1 l
  rw [hF] at he
  refine ⟨⟨he.hidden,he.power,he.total,hq.2⟩,?_⟩
  intro g hg m
  have ht := he.test g hg
  refine ⟨?_,ht.2⟩
  have hu : |J.transform g q-J.transform g p| ≤ J.span*J.ε :=
    (J.transform_noise q p hg).trans (mul_le_mul_of_nonneg_left hq.2 J.span_nonneg)
  apply (abs_sub_le _ (J.transform g p) _).trans
  apply (add_le_add hu ht.1).trans
  rw [Camera.charge,J.budget,mul_one]
  cases l <;> simp <;> linarith

end Fusion.Geometry
