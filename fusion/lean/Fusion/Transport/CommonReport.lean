module

public import Fusion.Transport.ModerateFlow

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island

theorem dominant_face : DominantFaceTarget := by
  intro R Q Θ Ω K l hr hq ht ho _ hl
  have hb := rapid_floor_pos R Q K ht
  have hp := rapid_cap_pos (Q := Q) hr ht
  have hx := face_scale_pos R Q Ω K hl
  let A := rapidFloor R Q Θ K
  obtain ⟨M,hm,h⟩ := bounded_weight R Q Θ Ω K A hr hq ht ho hb.le
  let B := max (A*M) (rapidCap R Q Θ)
  have hc : 0 < B := lt_max_of_lt_right hp
  refine ⟨max B (faceScale R Q Ω K l*B),hc.trans_le (le_max_left _ _),?_⟩
  rintro S F k θ e β ω rfl rfl ha hv hc' he hf
  have hh : β*F.weighted ≤ B := by
    rcases le_total β A with hu | hu
    · have h₁ := h S F k θ e β ω rfl rfl ha hv hc' hf hu
      exact le_max_of_le_left ((mul_le_mul_of_nonneg_left h₁ hf.2.1).trans (mul_le_mul_of_nonneg_right hu hm.le))
    exact le_max_of_le_right (rapid_weight hv hc' ha hf hu)
  refine ⟨le_max_of_le_left hh,le_max_of_le_right ?_⟩
  refine (mul_le_mul_of_nonneg_left (leader_weight hv ha hl he hf) hf.2.1).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh hx.le

end Fusion.Transport
