module

public import Fusion.Geometry.ReversalBench

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Bench

open Set Real

variable (H : Bench)

theorem available (R : ℝ) (p : ℕ) (h : 0 < R) :
    ∃ H : Bench, H.R = R ∧ H.p = p ∧ H.ready := by
  let H : Bench := ⟨R,8*R,R/200,p,h,by positivity,by positivity⟩
  have hh : √(1+(1/4:ℝ)^2) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  refine ⟨H,rfl,rfl,?_,?_⟩
  · change R/200 * √(1+(1/4:ℝ)^2) ≤ R/100
    nlinarith [mul_le_mul_of_nonneg_left hh h.le]
  change 1 / ((8*R)^2*(1+(1/4:ℝ)^2))*R^2 ≤ 1/40
  field_simp
  norm_num

theorem precision (n : ℕ) :
    (H.bank n).allowance ≤ 3*H.R^2/2000 ↔ 1000 ≤ n+1 := by
  have h := H.span
  change H.R^2-(1-1/4000)*(n*((H.R^2-H.R^2/4000)/(n+1:ℝ))) ≤ _ ↔ _
  have he : 0 < (n:ℝ)+1 := by positivity
  rw [← mul_le_mul_iff_left₀ he]
  have hi : (H.R^2-(1-1/4000)*(n*((H.R^2-H.R^2/4000)/(n+1:ℝ))))*(n+1:ℝ) =
      H.R^2*((n+1:ℝ)-(3999/4000)^2*n) := by
    field_simp
    ring
  rw [hi,show 3*H.R^2/2000*(n+1:ℝ) = H.R^2*(3/2000*(n+1:ℝ)) by ring,
    mul_le_mul_iff_right₀ (sq_pos_of_pos h)]
  constructor
  · intro hn
    by_contra! h'
    have h₀ : (n:ℝ) ≤ 998 := by exact_mod_cast (show n ≤ 998 by omega)
    linarith
  intro hn
  have h₁ : (999:ℝ) ≤ n := by exact_mod_cast (show 999 ≤ n by omega)
  linarith

theorem design : H.device.bendFits H.station H.K ∧
    H.device.sourceEnd H.station + H.device.distortion H.K ≤ 9 * H.R / 16 ∧
    H.device.bendHeight H.station + H.device.distortion H.K ≤ 9 * H.R / 16 := by
  have h := H.span
  simp only [Hardware.bendFits,Hardware.sourceEnd,Section.extreme,Hardware.bendHeight,
    Hardware.distortion,device,station,K]
  refine ⟨⟨by norm_num,by positivity,?_,?_,?_⟩,?_,?_⟩ <;> field_simp <;> norm_num

end Fusion.Geometry.Bench
