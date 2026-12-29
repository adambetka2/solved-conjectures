module

public import Fusion.Geometry.FoldRig

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open Probe Imaging MeasureTheory

variable {O : Optic} {A : Mount} {j J r x y z u v t h s Ω : ℝ} {c : Cell}

theorem radius_pos (O : Optic) : 0 < O.W := add_pos_of_nonneg_of_pos O.smear O.arm

theorem limit_pos (O : Optic) : 0 < O.L := by
  have := O.radius_pos
  unfold L
  positivity

theorem tolerance (O : Optic) : O.Δ ≤ O.H.R/100 := by linarith only [O.precise,O.H.span]

theorem bend_fit (O : Optic) : O.device.bendFits O.station O.H.K := by
  have h := O.H.span
  have hd : O.device.distortion O.H.K = O.H.R/3750 := by
    change (1/(50*O.H.R))^2*(O.H.R+O.H.R)^3/12 = O.H.R/3750
    field_simp
    ring
  rw [Hardware.bendFits,hd]
  simp only [Hardware.sourceEnd,Section.extreme,Hardware.bendHeight,
    device,station,Bench.K]
  refine ⟨by norm_num,by positivity,by field_simp; norm_num,?_,?_⟩ <;>
    linarith only [h,O.narrow]

theorem third_cost (O : Optic) (hn : 0 ≤ x) (hx : x ≤ y*O.H.R) :
    O.H.K^2*x^3 ≤ y^3*O.H.R/2500 := by
  have h := O.H.span
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hx 3) (sq_nonneg O.H.K)).trans_eq ?_
  unfold Bench.K
  field_simp
  ring

theorem ray_size (O : Optic) :
    O.device.legRange 8 ≤ 10*O.H.R ∧
    O.device.legError O.H.K 8 ≤ 2*O.H.R/5 ∧
    O.device.stripHeight O.H.K 8 ≤ 7*O.H.R/5 := by
  have h := O.H.span
  have hh : O.device.legRange 8 ≤ 10*O.H.R := by
    change (O.H.R+O.Δ)*8+O.H.R ≤ 10*O.H.R
    linarith only [O.tolerance,h]
  have hc : O.device.legError O.H.K 8 ≤ 2*O.H.R/5 := by
    have hu : 0 ≤ O.device.legRange 8 := by
      change 0 ≤ (O.H.R+O.Δ)*8+O.H.R
      have := O.clear
      positivity
    unfold Hardware.legError
    linarith only [O.third_cost hu hh]
  refine ⟨hh,hc,?_⟩
  change O.H.R+O.device.legError O.H.K 8 ≤ 7*O.H.R/5
  linarith only [hc]

theorem platform (O : Optic) : O.device.legFits O.station O.H.K 8 := by
  have h := O.H.span
  have hk := O.bend.1.trans_le O.bend.2
  obtain ⟨hr,he,hs⟩ := O.ray_size
  have hi : O.H.K*O.device.legRange 8 ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left hr hk.le).trans ?_
    unfold Bench.K
    field_simp
    norm_num
  refine ⟨hk,by norm_num,hi,?_,?_,?_⟩ <;>
    simp only [Hardware.planeDistance,Section.dipoleCap,device,station] at * <;>
    linarith only [he,hs,h,O.tolerance]

theorem leg_metric (O : Optic) :
    O.device.planeDistance O.station = 51*O.H.R/16 ∧
    O.station.dipoleCap = 529*O.H.R/800 := by
  simp only [Hardware.planeDistance,Section.dipoleCap,device,station]
  constructor <;> ring

theorem strip_pos (O : Optic) : 0 < O.device.stripHeight O.H.K 8 := by
  have := O.H.span
  have := O.clear
  change 0 < O.H.R+O.H.K^2*((O.H.R+O.Δ)*8+O.H.R)^3
  positivity

theorem span_error (O : Optic) :
    O.H.K^2*O.device.phaseLength O.station O.H.K 8^3 ≤ 216*O.H.R/2500 := by
  have hs := O.ray_size.2.2
  have hh := O.H.span
  have ht := O.strip_pos
  have hq : O.station.M = 1/4 := rfl
  have hu : 0 ≤ O.device.phaseLength O.station O.H.K 8 ∧
      O.device.phaseLength O.station O.H.K 8 ≤ 6*O.H.R := by
    rw [Hardware.phaseLength,O.leg_metric.1,O.leg_metric.2,hq]
    constructor <;> linarith only [hs,hh,ht]
  linarith only [O.third_cost hu.1 hu.2]

theorem distortion (O : Optic) :
    O.device.planeError O.station O.H.K 8 ≤ 7*O.H.R/5 ∧
    O.device.stripHeight O.H.K 8 + O.H.K^2*O.device.phaseLength O.station O.H.K 8^3/3 ≤
      3*O.H.R/2 := by
  have hh : O.station.M = 1/4 := rfl
  rw [Hardware.planeError,O.leg_metric.2,hh]
  constructor <;> linarith only [O.ray_size.2.2,O.H.span,O.span_error]

theorem margin (O : Optic) :
    O.device.planeError O.station O.H.K 8 < O.device.planeDistance O.station ∧
    1 ≤ O.device.lowerSlope O.station O.H.K 8 ∧
    O.device.upperSlope O.station O.H.K 8 ≤ 5 := by
  have h := O.H.span
  have hr : O.device.P.R = O.H.R := rfl
  rw [Hardware.lowerSlope,Hardware.upperSlope,hr,le_div_iff₀ h,div_le_iff₀ h]
  refine ⟨?_,?_,?_⟩ <;> linarith only [O.leg_metric.1,h,O.distortion.1]

theorem total_error (O : Optic) : O.device.labelError 8 ≤ 15*O.Δ := by
  have h := O.H.span
  change (8-1)*(O.Δ*O.H.R+(O.H.R+O.Δ)*O.Δ)/O.H.R ≤ 15*O.Δ
  rw [div_le_iff₀ h]
  linarith only [mul_le_mul_of_nonneg_right O.tolerance O.clear.le,mul_pos O.clear h]

end Fusion.Geometry.Optic
