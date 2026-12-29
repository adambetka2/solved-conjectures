module

public import Fusion.Geometry.BentDomain

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport

namespace Hardware

variable {S : Section} {D : Hardware} {K h : ℝ}

theorem band_choice (hb : D.bendFits S K) (hp : 0 < D.P.p ∨ 0 < D.P.w)
    (hh : h ∈ Ioc 0 1) : ∃ ρ l, D.bendBand S ρ h l := by
  have hh' := hh.1
  obtain ⟨l,hl,hw⟩ : ∃ l : ℝ, 0 < l ∧
      (2 * l ≤ D.P.w * h ∨ 0 < D.P.p ∧ 2 * l ≤ D.P.b * h ^ D.P.p) := by
    rcases hp with hp|hp
    · have := D.P.width
      exact ⟨D.P.b * h ^ D.P.p / 2, by positivity,Or.inr ⟨hp,by linarith⟩⟩
    · exact ⟨D.P.w * h / 2,by positivity,Or.inl (by linarith)⟩
  let ρ := min (D.P.R * D.C.Q) (min (S.M * l ^ 2 / 64) (D.C.Q * l / 16))
  have hr := D.P.span
  have hq := D.depth
  have hm := hb.1
  have hi : ρ ≤ min (S.M * l ^ 2 / 64) (D.C.Q * l / 16) := min_le_right _ _
  refine ⟨ρ,l,⟨by unfold ρ; positivity,min_le_left _ _⟩,hh,hl,hw,?_,?_⟩
  · linarith [(le_min_iff.mp hi).1]
  · linarith [(le_min_iff.mp hi).2]

theorem uniform_curve (hb : D.bendFits S K) (hp : 0 < D.P.p ∨ 0 < D.P.w)
    {e : ℝ} (he : 0 < e) :
    ∃ a₁ : ℝ, 0 < a₁ ∧ ∀ a (ha : 0 < a), a ≤ a₁ → (D.narrow a ha).curveTracks S K e := by
  let h := min 1 (e / 8)
  have hh : h ∈ Ioc (0:ℝ) 1 := ⟨by unfold h; positivity,min_le_left _ _⟩
  obtain ⟨ρ,l,hw⟩ := band_choice hb hp hh
  obtain ⟨A,hA,hth⟩ := (curve_bounds D.P.R D.C.Q (D.coefficient S) ρ D.P.span
    D.depth (D.coefficient_pos S).le hw.1.1 hw.1.2).2 (e / 2) (by positivity)
  have hn : 0 < √(1 + S.M ^ 2) := by positivity
  refine ⟨A / √(1 + S.M ^ 2),by positivity,?_⟩
  intro a ha hb' k hk α z u hs hu c hc F hf σ hσ
  have h₁ := bent_charges (narrow_fit hb ha) hk hs hu hc (ρ := ρ) (h := h) (l := l) hw
  have h₂ := admissible_bend (narrow_fit hb ha) hk hs hu hc
  have h₃ : c.a ≤ A := by rw [hc.1]; exact (le_div_iff₀ hn).mp hb'
  refine (hth c F k _ hc.2.1 hc.2.2.1 h₃ h₂ le_rfl hf σ hσ).trans ?_
  have h₄ : h ≤ e / 8 := min_le_right _ _
  linarith only [h₁,h₄]

end Hardware

theorem bent_transfer : BendingTarget := by
  refine ⟨?_,?_⟩
  · intro c k ρ h l hm hs hk hc hi hρ hh hl hw
    exact ⟨Source.label_cover hm hs hk hc hρ hh hl hw,Source.corner_cover hm hs hk hc hi hρ hh hl hw⟩
  intro D S K hb
  refine ⟨?_,fun _ _ _ => Hardware.bend_tracks hb,fun hp _ => Hardware.uniform_curve hb hp⟩
  intro k hk A Z u hs hu
  refine ⟨fun B => Hardware.curve_exists B hb hk hs hu,?_⟩
  intro c hc
  have he := Hardware.admissible_bend hb hk hs hu hc
  refine ⟨he,?_⟩
  intro ξ hξ
  obtain ⟨hx,hy⟩ := Hardware.raw_input hc k ξ
  refine ⟨hx,hy,?_⟩
  have hh : |c.d + ξ - c.d| ≤ c.w + c.b := by simpa using hξ
  rw [Magnet.h,hx,hy]
  exact ⟨lt_of_lt_of_le (by norm_num) (Source.angle_range hk.1 he.2.1 hh),
    Hardware.input_bend hc hk hh⟩

end Fusion.Geometry
