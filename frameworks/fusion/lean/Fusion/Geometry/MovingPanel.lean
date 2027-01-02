module

public import Fusion.Geometry.MovingFlow
public import Fusion.Geometry.PeakPanel

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Real Transport Island

variable {S : Section} {D : Hardware} {X : CoilLine} {K V k ξ u a ζ ν l s C : ℝ} {c : Cell}

theorem moving_panel (hr : D.peakRange S X K V) (hl : D.sheltered S X K l)
    (hs : s ∈ Ioc 0 (1/4)) (hC : 0 < C)
    (ht : shearUpper D.P.R D.C.Q (D.coefficient S) ν l s C) :
    ∃ a₁, 0 < a₁ ∧ D.press S X K ν s a₁ := by
  let a₁ := D.C.Q / (C*√(1+S.M^2))
  have hQ := D.depth
  refine ⟨a₁, by unfold a₁; positivity,?_⟩
  intro P H A hP hH hA
  have hb : 0 < 2 * D.C.B * H := mul_pos (mul_pos (by norm_num) D.C.window) hH
  obtain ⟨B,h₁,h₂,h₃,hα,hγ,hc,hρ⟩ := limits_reserve hs hP hb hA
  refine ⟨B,h₁,h₂,h₃,hα,hγ,hc,hρ,?_⟩
  intro k hk ξ u hξ hu a ha ζ hζ hₐ c F hf d hd
  obtain ⟨v,hv⟩ := shear_cell hr hl hk hξ hu hf
  obtain ⟨_,he,hR',hQ',_⟩ := flow_admissible hr hk hξ hu hf.1
  have ha' : C*(c.a+c.R*ζ) ≤ D.C.Q := by
    rw [he,hR']
    apply (mul_le_mul_of_nonneg_left (cross_width hζ a _ S.M D.P.span.le) hC.le).trans
    unfold a₁ at hₐ
    rw [le_div_iff₀ (by positivity)] at hₐ
    unfold layer
    linarith
  obtain ⟨hw,hq⟩ := (ht c F k _ ζ v hR' hQ' hv).1 ha'
  simp only [Flux.observed,ite_true] at hw
  have hm := Flux.moving_total hv.steady
  unfold Flux.total at hm
  obtain ⟨hleft,hright,hwall⟩ := hd
  have hl' : load F.plus ≤ 1 - s := by linarith [load_nonneg F.minus]
  have hr' : load F.minus ≤ 1 - s := by linarith [load_nonneg F.plus]
  have hq' : F.escape ≤ 1 - s := by linarith
  apply Limits.negative_margin
  · rw [hα]
    nlinarith only [hs.1,hl',(abs_le.mp hleft).2,hρ,sq_nonneg s]
  · rw [hα]
    nlinarith only [hs.1,hr',(abs_le.mp hright).2,hρ,sq_nonneg s]
  · rw [hγ,hc]
    apply le_min <;> nlinarith only [hs.1,hq',(abs_le.mp hwall).2,hρ,sq_nonneg s]

end Fusion.Geometry.Hardware
