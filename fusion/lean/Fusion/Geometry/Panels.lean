module

public import Fusion.Geometry.Footprint
public import Fusion.Geometry.Advantage

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set

namespace Hardware

variable {D : Hardware} {S : Section} {B : Limits} {J : Access}
    {H r z x s τ e w b : ℝ} {hH : 0 < H}

theorem face_threshold (B : Limits) (hH : 0 < H) (hw : 0 < w) (hτ : τ < 1) (u : ℝ) :
    B.power * u / (2 * H * B.peakAverage * (1 - τ)) ≤ w ↔
      u ≤ (B.face H w hH hw).α * (1 - τ) := by
  have hh := B.thermal
  have hp := B.input
  have ht := sub_pos.mpr hτ
  change _ ↔ u ≤ (2 * H * w * B.peakAverage) / B.power * (1 - τ)
  rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hp]
  constructor <;> intro h <;> linarith

theorem face_mono (B : Limits) (hH : 0 < H) (hb : 0 < b) (hw : 0 < w) (h : b ≤ w) :
    (B.face H b hH hb).α ≤ (B.face H w hH hw).α := by
  change 2 * H * b * B.peakAverage / B.power ≤ 2 * H * w * B.peakAverage / B.power
  have ht := B.thermal
  have hp := B.input
  gcongr

theorem panel_bounds (hτ : τ ∈ Ioo 0 1) (hw : w ∈ D.panels S B J H hH r z x s τ e) :
    D.entry S ∧ D.minimumPanel S B H z τ e ≤ w ∧
    ∀ b : ℝ, D.minimumPanel S B H z τ e ≤ b → b ≤ w → b ∈ D.panels S B J H hH r z x s τ e := by
  obtain ⟨hw,hc,he,ht,hz,hx,hs,hh,hd,hl,hq,hf⟩ := hw
  have h₀ : D.entry S := entry_of_clear (D := D.window w hw) hc
  have h₁ : D.leastWindow S ≤ w := width_condition hc
  have h₂ : D.minimumPanel S B H z τ e ≤ w :=
    max_le h₁ ((face_threshold B hH hw hτ.2 _).mpr hl)
  refine ⟨h₀,h₂,?_⟩
  intro b hb hbw
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp hb
  have hb' := (width_pos h₀).trans_le h₃
  have hm := mul_le_mul_of_nonneg_right (face_mono B hH hb' hw hbw)
    (add_nonneg zero_le_one ht.le)
  refine ⟨hb', width_sufficient (D := D.window b hb') h₀ h₃, he,ht,hz,hx,hs,hh,hd,
    (face_threshold B hH hb' hτ.2 _).mp h₄,hq,?_⟩
  rcases hf with ⟨h,hf⟩ | ⟨h,hf⟩
  · have hβ : (B.face H b hH hb').β = (B.face H w hH hw).β := rfl
    have hγ : (B.face H b hH hb').γ = (B.face H w hH hw).γ := rfl
    have hρ : (B.face H b hH hb').redistribution = (B.face H w hH hw).redistribution := rfl
    refine Or.inl ⟨h,?_⟩
    rw [hβ,hγ,hρ]
    linarith only [hm,hf]
  · exact Or.inr ⟨h,le_trans (add_le_add_left (add_le_add_left hm e) B.redistribution) hf⟩

theorem panel_minimum (hτ : τ ∈ Ioo 0 1) (h : (D.panels S B J H hH r z x s τ e).Nonempty) :
    IsLeast (D.panels S B J H hH r z x s τ e) (D.minimumPanel S B H z τ e) := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨_,hb,hc⟩ := panel_bounds hτ hw
  exact ⟨hc _ le_rfl hb, fun _ hw => (panel_bounds hτ hw).2.1⟩

end Hardware

theorem minimum_area : AreaTarget := by
  intro D S
  refine ⟨D.clear_iff S, ?_, ?_, ?_⟩
  · exact ⟨fun h => ⟨_, (Hardware.smallest h).1⟩, by
      rintro ⟨b,hb,hc⟩
      exact Hardware.entry_of_clear (D := D.window b hb) hc⟩
  · exact fun h => ⟨D.greatest S, Hardware.necessary_width h, Hardware.smallest h,
      fun _ _ _ _ _ he => Hardware.admissible_root h he⟩
  intro B J H r z x s τ e hH ht hs b F
  refine ⟨?_, fun hn => Hardware.panel_minimum ht hn, ?_⟩
  · constructor
    · intro hn
      obtain ⟨hb,hc,h⟩ := (Hardware.panel_minimum ht
        (show (D.panels S B J H hH r z x s τ e).Nonempty from hn)).1
      exact ⟨Hardware.entry_of_clear (D := D.window b hb) hc,hb,h⟩
    · rintro ⟨he,hb,h⟩
      exact ⟨b,hb,Hardware.width_sufficient (D := D.window b hb) he (le_max_left _ _),h⟩
  intro hbox h w hw hw'
  obtain ⟨_,hc,hg⟩ := hw
  exact Hardware.value_gap (D := D.window w hw') hbox hc hs h hg

end Fusion.Geometry
