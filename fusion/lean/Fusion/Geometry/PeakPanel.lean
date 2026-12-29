module

public import Fusion.Geometry.InteriorOdds
public import Fusion.Geometry.TiltBalance

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Real Transport

variable {S : Section} {D : Hardware} {X : CoilLine} {K V k ξ u ρ s a : ℝ} {c : Cell}

theorem outlet_reserve (hr : D.peakRange S X K V) (hp : D.peakInput S X K ρ s)
    (hk : k ∈ Ioc 0 K) (hξ : |ξ| ≤ X.U) (hu : |u| ≤ S.I) {ha : 0 < a}
    (hc : (D.narrow a ha).bendMatch S (X.normal S ξ) (X.tangent S ξ) u c) :
    s ≤ c.curvedReference k (D.coefficient S) 0 ∧
    ∀ σ, (σ = 1 ∨ σ = -1) → c.curvedReference k (D.coefficient S) σ ≤ 1 - s := by
  have ht := hp k hk ξ u hξ hu a ha c hc
  have hs : Island.admissible c k (D.coefficient S) :=
    admissible_bend (D := D.narrow a ha) (narrow_fit hr.1 ha) hk (CoilLine.state hr.2.2.2.1 hξ) hu hc
  constructor
  · have hb : branch 0 := Or.inr (Or.inr rfl)
    have h := (c.curved_compare hs 0 hb (continuous_const (y := s)) (continuous_const (y := 1))
      fun x hx => ⟨(ht x hx).2.2.2.1,(c.curved_at hs 0 hb x hx).2⟩).1
    rwa [Cell.incident_const] at h
  · intro σ hσ
    have hb : branch σ := hσ.imp_right Or.inl
    have h := (c.curved_compare hs σ hb (continuous_const (y := 0)) (continuous_const (y := 1-s))
      fun x hx => ⟨(c.curved_at hs σ hb x hx).1,(ht x hx).2.2.2.2 σ hσ⟩).2
    rwa [Cell.incident_const] at h

theorem limits_reserve {power area wallArea : ℝ} (hs : s ∈ Ioc 0 (1/4))
    (hP : 0 < power) (hA : 0 < area) (hW : 0 < wallArea) :
    ∃ B : Limits, B.power = power ∧ B.area = area ∧ B.wallArea = wallArea ∧
      B.α = 1 - s / 2 ∧ B.γ = 1 - s / 2 ∧ B.capture = s / 2 ∧ B.redistribution = s / 8 := by
  have hs₀ := hs.1
  have hs₁ := hs.2
  have ht : 0 < 1 - s / 2 := by linarith
  let B : Limits := ⟨power,area,wallArea,(1-s/2)*power/area,(1-s/2)*power/wallArea,
    s/2,s/8,hP,hA,hW,by positivity,by positivity,⟨by linarith, by linarith⟩,by positivity⟩
  refine ⟨B,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
  · change area * ((1-s/2)*power/area) / power = _
    field_simp
  · change wallArea * ((1-s/2)*power/wallArea) / power = _
    field_simp

theorem panel_reserve (hr : D.peakRange S X K V) (hp : D.peakInput S X K ρ s)
    (hs : s ∈ Ioc 0 (1/4)) : ∃ a₁, 0 < a₁ ∧ D.panelReserve S X K s a₁ := by
  have hw : 0 < D.P.w := D.P.width.trans_le hr.2.2.2.2.1
  have hl := hs.1
  obtain ⟨a₁,ha₁,hf⟩ := uniform_curve hr.1 (Or.inr hw) (show 0 < s/8 by positivity)
  refine ⟨a₁,ha₁,?_⟩
  intro P H A hP hH hA
  have hb : 0 < 2 * D.C.B * H := mul_pos (mul_pos (by norm_num) D.C.window) hH
  obtain ⟨B,h₁,h₂,h₃,hα,hγ,hc,hρ⟩ := limits_reserve hs hP hb hA
  refine ⟨B,h₁,h₂,h₃,hα,hγ,hc,hρ,?_⟩
  intro k hk ξ u hξ hu a ha hₐ c F d hd
  obtain ⟨hwall,hside⟩ := outlet_reserve hr hp hk hξ hu hd.1
  obtain ⟨ha',hb',hc'⟩ := curved_distance hk (CoilLine.state hr.2.2.2.1 hξ) hu (hf a ha hₐ) hd
  change |d.left - c.curvedReference k (D.coefficient S) 1| ≤ s/8 + B.redistribution at ha'
  change |d.right - c.curvedReference k (D.coefficient S) (-1)| ≤ s/8 + B.redistribution at hb'
  change |d.wall - (1 - c.curvedReference k (D.coefficient S) 0)| ≤ s/8 + B.redistribution at hc'
  apply Limits.negative_margin
  · rw [hα]
    nlinarith only [hl,hside 1 (Or.inl rfl),(abs_le.mp ha').2,hρ,sq_nonneg s]
  · rw [hα]
    nlinarith only [hl,hside (-1) (Or.inr rfl),(abs_le.mp hb').2,hρ,sq_nonneg s]
  · rw [hγ,hc]
    apply le_min <;> nlinarith only [hl,hwall,(abs_le.mp hc').2,hρ,sq_nonneg s]

end Fusion.Geometry.Hardware
