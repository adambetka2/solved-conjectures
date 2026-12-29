module

public import Fusion.Geometry.PeakLanding
public import Fusion.Transport.InteriorPower

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Real Transport

variable {S : Section} {D : Hardware} {X : CoilLine} {K V k ξ u l x : ℝ} {c : Cell}

theorem pad_limits (hl : 0 < l) (hs : D.sheltered S X K l) :
    l < D.P.R ∧ l < D.C.Q ∧ l*l/2 ∈ Ioc 0 (D.P.R*D.C.Q) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hs
  have ha := D.distortion_nonneg K
  have hb := D.P.width
  have hw := D.P.thickness
  have hi := S.reach
  have hu := X.size
  have hm := mul_nonneg S.nonneg (add_nonneg hw hb.le)
  have hr : l < D.P.R := by linarith
  have hq : l < D.C.Q := by linarith
  exact ⟨hr,hq,by positivity, (half_le_self (by positivity)).trans
    (mul_le_mul hr.le hq.le hl.le D.P.span.le)⟩

theorem pad_position (hs : D.sheltered S X K l) (hk : k ∈ Ioc 0 K)
    (hξ : |ξ| ≤ X.U) (hu : |u| ≤ S.I)
    (hc : D.bendMatch S (X.normal S ξ) (X.tangent S ξ) u c) (hx : |x - c.d| ≤ c.w + c.b) :
    let a := bentX k x (c.sourceY x)
    let b := bentY k x (c.sourceY x)
    l ≤ a ∧ a + l ≤ c.R ∧ l ≤ b ∧ b + l ≤ c.Q := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hs
  obtain ⟨hr,hq,hm,hw,hb,_⟩ := bend_sizing hc
  obtain ⟨hd,he,_⟩ := hc.2.2.2.2.2.2
  rw [(X.displacement S ξ).1] at hd
  rw [(X.displacement S ξ).2] at he
  have hz := abs_le.mp (input_bend hc hk hx)
  rw [hw,hb] at hx
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨ha,hb'⟩ := abs_le.mp hξ
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  have hm₁ := mul_le_mul_of_nonneg_left hx₁ S.nonneg
  have hm₂ := mul_le_mul_of_nonneg_left hx₂ S.nonneg
  dsimp only [bentX,bentY]
  rw [hr,hq]
  have hY : c.sourceY x = X.baseY S - ξ + u - S.M * (x-c.d) := by rw [Cell.sourceY,he,hm]
  exact ⟨by linarith only [h₁,hx₁,hd,hz.1,ha,hu₂],
    by linarith only [h₂,hx₂,hd,hz.2,hb',hu₁],
    by linarith only [h₃,hm₂,hY,hz.1,hb',hu₁],
    by linarith only [h₄,hm₁,hY,hz.2,ha,hu₂]⟩

theorem pad_product {a b R Q : ℝ} (hl : 0 < l) (ha : l ≤ a) (ha' : a+l ≤ R)
    (hb : l ≤ b) (hb' : b+l ≤ Q) :
    2 * (l*l/2) ≤ |a*b| ∧ |a*b| + 2 * (l*l/2) ≤ R * Q := by
  rw [abs_of_pos (mul_pos (hl.trans_le ha) (hl.trans_le hb))]
  have hh := mul_le_mul ha' hb' (by linarith) (by linarith)
  have h₀ := mul_le_mul ha hb hl.le (hl.le.trans ha)
  constructor
  · linarith
  · linarith [mul_nonneg (hl.le.trans ha) hl.le, mul_nonneg (hl.le.trans hb) hl.le]

end Fusion.Geometry.Hardware
