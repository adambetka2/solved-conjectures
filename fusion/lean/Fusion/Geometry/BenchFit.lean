module

public import Fusion.Geometry.BenchScale

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Bench

open Set Real

variable (H : Bench)

theorem leg_fit : H.device.legFits H.station H.K 8 := by
  have h := H.span
  simp only [Hardware.legFits,Hardware.stripHeight,Hardware.legError,Hardware.legRange,
    Hardware.planeDistance,Section.dipoleCap,device,station,K]
  refine ⟨by positivity,by norm_num,?_,?_,?_,?_⟩ <;> field_simp <;> norm_num

theorem leg_ratios :
    H.device.planeError H.station H.K 8 < H.device.planeDistance H.station ∧
    H.device.labelError 8 ≤ 71 * H.R / 1000000 ∧
    H.device.upperSlope H.station H.K 8 ∈ Icc 0 (21/5) ∧
    H.device.stripHeight H.K 8 + H.K^2 * H.device.phaseLength H.station H.K 8 ^ 3 / 3 ∈
      Icc 0 (33 * H.R / 25) := by
  have h := H.span
  simp only [Hardware.upperSlope,Hardware.planeError,Hardware.labelError,Hardware.phaseLength,
    Hardware.stripHeight,Hardware.legError,Hardware.legRange,Hardware.planeDistance,
    Section.dipoleCap,device,station,K]
  refine ⟨?_,?_,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> field_simp <;> norm_num
  exact h.le

theorem clearance : H.fit := ⟨H.design.1,H.leg_fit,H.leg_ratios.1⟩

theorem measurement {B : Magnet} (hb : H.setting B) {T : Survey} (ht : H.surveyed B T)
    (σ : ℝ) :
    T.bound H.device H.station H.K 8 σ ≤ H.meter.δ := by
  obtain ⟨he,hv,ht,ha,hz,hu⟩ := ht
  have hm := hb.2.1
  have hm' := hv.2.2.2.1
  have hc : |T.model.center H.device.C.D σ - T.actual.center H.device.C.D σ| ≤
      9 * H.tolerance/4 := by
    rw [he,Magnet.center,Magnet.center,hm,hm']
    change |(1/4:ℝ)*(σ*H.device.C.D)-1/4*T.model.A+T.model.Z-T.model.u -
      (1/4*(σ*H.device.C.D)-1/4*B.A+B.Z-B.u)| ≤ _
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hz).1,
      (abs_le.mp hz).2,(abs_le.mp hu).1,(abs_le.mp hu).2]
  have hn : |T.model.translation - T.actual.translation| ≤ 43 * H.tolerance/16 := by
    rw [he,Magnet.translation,Magnet.translation,hm,hm',abs_le]
    simp only [station]
    constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hz).1,
      (abs_le.mp hz).2,(abs_le.mp hu).1,(abs_le.mp hu).2]
  obtain ⟨_,hl,⟨hu₀,hu₁⟩,⟨hn₀,hn₁⟩⟩ := H.leg_ratios
  have hd := H.span
  have h₁ := mul_le_mul_of_nonneg_left hl hd.le
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hu₁ hd.le) (add_le_add ht hc)
    (add_nonneg hv.2.2.2.2.2.2.2.2 (abs_nonneg _)) (by positivity)
  have h₃ := mul_le_mul hn₁ hn (abs_nonneg _) (by positivity)
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans ?_
  change _ ≤ H.R^2/4000
  unfold tolerance
  nlinarith

end Fusion.Geometry.Bench
