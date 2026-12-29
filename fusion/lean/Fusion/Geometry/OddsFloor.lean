module

public import Fusion.Geometry.CurvedChoice
public import Fusion.Geometry.BentPower
public import Fusion.Geometry.Margins
public import Fusion.Transport.CrossingOrder

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Real Transport

variable {K k A Z u x z s₀ s σ t : ℝ} {S : Section} {D : Hardware} {c : Cell}

theorem ceiling_square {R Q : ℝ} (hk : k ∈ Ioc 0 K) (h : K * (R + Q) ≤ 1 / 2)
    (hR : 0 < R) (hQ : 0 < Q) :
    0 ≤ curvature k R Q ∧ curvature k R Q ≤ curvature K R Q ∧ curvature K R Q ≤ 1 / 4 := by
  have hp := hk.1
  unfold curvature
  refine ⟨by positivity,by gcongr; exact hk.2,?_⟩
  have ht := hp.trans_le hk.2
  rw [← mul_pow]
  nlinarith [show 0 ≤ K * (R + Q) by positivity]

theorem odds_lower {q q' : ℝ} (hl : 0 ≤ q) (hu : q ≤ q') (hq : q' ≤ 1/4)
    (hs : s₀ ∈ Ioc 0 1) :
    (1 - q') * s₀ / (1 - q' * s₀) ≤ (1 - q) * s₀ / (1 - q * s₀) := by
  have hd : 0 < 1 - q * s₀ := by nlinarith [hs.2]
  have he : 0 < 1 - q' * s₀ := by nlinarith [hs.2]
  rw [div_le_div_iff₀ he hd]
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) hs.1.le) (sub_nonneg.mpr hs.2)]

theorem far_share (hb : D.bendFits S K) (hk : k ∈ Ioc 0 K)
    (ht : S.state S.M A Z) (hu : |u| ≤ S.I) (hc : D.bendMatch S A Z u c)
    (hf : D.farFloor S K x s₀ s) (hσ : branch σ) (hi : |t - c.d| ≤ c.w + c.b)
    (hx : x ≤ |bentX k t (c.sourceY t)|) (hp : σ = 0 ∨ 0 < σ * bentX k t (c.sourceY t)) :
    s ≤ curvedShare k (D.coefficient S) c.R c.Q σ
      (bentX k t (c.sourceY t)) (bentY k t (c.sourceY t)) := by
  obtain ⟨h₀,h₁,h₂,h₃,_,h₄,h₅⟩ := hf
  obtain ⟨_,hQ,hY⟩ := input_bound hc ht hu hi
  have he := input_bend hc hk hi
  have hd : |bentY k t (c.sourceY t)| ≤ D.bendHeight S + D.distortion K :=
    (abs_add_le _ _).trans (add_le_add hQ he)
  have hy : 0 < bentY k t (c.sourceY t) := by unfold bentY; linarith [(abs_le.mp he).1]
  have hm := admissible_bend hb hk ht hu hc
  obtain ⟨hr,hq⟩ := hm.2.2.2 t hi
  have hl : layer D.ℓ S.M ^ 2 = D.ℓ ^ 2 * (1 + S.M ^ 2) := by
    rw [layer,mul_pow,sq_sqrt (by positivity)]
  have hs := point_floor c.span c.depth (by rw [hc.2.2.1]; exact h₁)
    (D.layer_pos S.M) hl.le h₂ h₃ (by rw [hc.2.1,hc.2.2.1, ← mul_assoc 2]; exact h₄)
    hx hr hd hp
  rw [extendedShare,ite_eq_right (fun h => hy.ne' h.1),hl] at hs
  have hg := (curved_odds k (D.coefficient S) c.R c.Q _ _ c.span c.depth hk.1.le
    hm.2.1 hm.2.2.1 hr hq).2 σ hσ
  obtain ⟨ha,hb',hc'⟩ := ceiling_square hk hb.2.2.1 D.P.span D.depth
  refine (h₅.trans (odds_lower ha hb' hc' h₃)).trans ?_
  have h := (hg.2.2.2 s₀ h₃.1.le hs).1
  rw [hc.2.1,hc.2.2.1] at h ⊢
  assumption

end Fusion.Geometry.Hardware
