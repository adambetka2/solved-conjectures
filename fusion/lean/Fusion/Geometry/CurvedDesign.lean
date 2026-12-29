module

public import Fusion.Geometry.SensorReserve
public import Fusion.Geometry.BendReserve
public import Fusion.Geometry.ScanDecision

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set

theorem Hardware.motion_reserve {D : Hardware} {S : Section} {K τ E : ℝ}
    (hi : S.extreme S.M ≤ S.I) (hb : D.P.b = S.M * S.T / 2)
    (hw : D.P.w = D.P.b * τ ^ D.P.p / 8) (hw' : 8 * D.P.w ≤ D.P.b)
    (hd : D.distortion K < D.P.w) (he : E ∈ Icc 0 D.P.w) :
    D.safeMotion S K D.P.w τ E := by
  have hh : S.M * S.T ≤ S.extreme S.M := by
    unfold Section.extreme
    linarith [S.normal, mul_nonneg S.lever.le S.nonneg]
  exact ⟨⟨by unfold Section.stroke; linarith [he.1,he.2],
    by unfold Section.stroke; linarith [he.1]⟩,by linarith [he.1,he.2]⟩

theorem curved_family : CurvedFamilyTarget := by
  intro S R ℓ δ η J H H₃ p hm hT hi hy hr hℓ hp hδ hη _ _ hW hH₃
    power wallArea wallAverage capture hpower hwall hlimit hc
  let γ := wallArea * wallAverage / power
  let τ := min (1 / 4) (min γ (1 - capture)) / 16
  have hg : 0 < γ := by unfold γ; positivity
  have ht : 0 < τ :=
    div_pos (lt_min (by norm_num) (lt_min hg (sub_pos.mpr hc.2))) (by norm_num)
  have ht' : τ ≤ 1 / 64 := by
    unfold τ
    linarith [min_le_left (1 / 4 : ℝ) (min γ (1 - capture))]
  let b := S.M * S.T / 2
  let w := b * τ ^ p / 8
  have hb : 0 < b := by unfold b; positivity
  have hw : 0 < w := by unfold w; positivity
  have hw' : 8 * w ≤ b := by
    unfold w
    linarith [mul_le_of_le_one_right hb.le (pow_le_one₀ ht.le (by linarith : τ ≤ 1) (n := p))]
  have hR := hδ.1.trans_lt hδ.2
  let P : Pulse := ⟨p,R,R,b,w,hR,hR,hb,hw.le⟩
  obtain ⟨ζ,ω,K₀,hζ,hω,hK₀,hread⟩ := Section.sensor_reserve hm hW hw
  obtain ⟨⟨P',C,g,hG,hD⟩,K,V,hP,hg',hd,he,hK,hf,hv,hdist,hΔ,hfloor⟩ :=
    Hardware.bend_reserve (P := P) hm hT hy hr hℓ hδ hη rfl hw hw' ht ht' hK₀
  change P' = P at hP
  subst P'
  let D : Hardware := ⟨P,C,g,hG,hD⟩
  have harea : 0 < 2 * D.C.B * H₃ := mul_pos (mul_pos (by norm_num) C.window) hH₃
  obtain ⟨B,h₁,h₂,h₃,h₄,h₅,hα,hτ,_⟩ := Limits.calibrated hpower harea hwall hlimit hc
  have hγ : B.γ = γ := by rw [Limits.γ,h₃,h₄,h₁]
  have hρ : B.redistribution = τ := by rwa [hγ] at hτ
  obtain ⟨hz,_,h₆,h₇,h₈⟩ := Limits.margin_data hα
    (by rw [hγ,h₅] : τ = min (1/4) (min B.γ (1 - B.capture)) / 16) ht
  have htest : D.thermalTest S B K D.P.w τ (1 - 2*τ) (1 - 4*τ) τ τ := by
    unfold Hardware.thermalTest
    rw [hρ]
    refine ⟨ht.le,ht,hz,hfloor,h₆,h₇,?_,h₈⟩
    change b + w + D.distortion K + w ≤ S.M * S.T
    change D.distortion K < w at hΔ
    linarith [show b = S.M * S.T / 2 from rfl]
  obtain ⟨a₁,ha₁,hpass⟩ := (curved_decision D S B K V hf hv).2.2 (Or.inl hp) τ ht
  refine ⟨D,B,K,V,ζ,ω,τ,a₁,rfl,rfl,hg',hd,he,hf,hv,hdist,h₁,h₂,h₃,h₄,h₅,hα,
    hρ.symm.trans hτ,hρ,ht,rfl,rfl,hw,hζ,hω,ha₁,htest,?_⟩
  intro k hk a ha hₐ X hJ hH hx
  obtain ⟨hcal,hrot,hscan,hthree⟩ :=
    hread k ⟨hk.1,hk.2.trans hK⟩ X hJ hH hx
  have hdec := hpass a ha hₐ k hk X hcal D.P.w τ (1 - 2*τ) (1 - 4*τ) τ htest
  have hmo := fun {E : ℝ} (h : E ∈ Icc 0 w) =>
    Hardware.motion_reserve (D := D) (τ := τ) hi rfl rfl hw' hΔ h
  have hdec' := hdec
  obtain ⟨_,_,_,_,_,hr',hn',hs'⟩ := hdec'
  refine ⟨hcal,hdec,hmo hrot,(hr' (hmo hrot)).2.2,fun hn =>
    ⟨hscan hn,(hn' (hscan hn)).2⟩,fun hn => ⟨hmo (hthree hn),?_⟩⟩
  exact (hs' (by rwa [Section.span,hJ,hH]) (hmo (hthree hn))).2.2

end Fusion.Geometry
