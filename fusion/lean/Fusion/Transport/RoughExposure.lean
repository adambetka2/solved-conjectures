module

public import Fusion.Transport.RoughFace
public import Fusion.Transport.RoughTail

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Geometry Wave

theorem rough_exposure : RoughExposureTarget := by
  intro B
  have hc := face_scale_pos B.R B.Q (B.Ω+1) B.K B.pad
  let L := 2*tailCost B*streamCap B/gainFloor B.R B.Q B.Θ
  let W := faceScale B.R B.Q (B.Ω+1) B.K B.l*streamCap B
  refine ⟨max L W,lt_max_of_lt_right (mul_pos hc (cap_pos B)),?_⟩
  intro S F k θ d v hb hd ho hv hf hn hp
  have a : Active B F k θ d v := ⟨hb,hd,ho,hv,hf,hn,hp⟩
  have hz : 0 ≤ 1+d.ζ := by have := hd.2.2.2; positivity
  exact ⟨a.weighted,a.tail.trans (mul_le_mul_of_nonneg_right (le_max_left L W) hz),
    a.face.trans (mul_le_mul_of_nonneg_right (le_max_right L W) hz)⟩

end Fusion.Transport
