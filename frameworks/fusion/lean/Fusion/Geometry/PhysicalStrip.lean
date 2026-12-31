module

public import Fusion.Geometry.Landings
public import Fusion.Geometry.BentPower
public import Fusion.Transport.BandPower

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Hardware

theorem physical_strip : RegistrationTarget := by
  intro D S K V ρ h l hb hl hp hw
  obtain ⟨C,hC,hh⟩ := band_bounds D.P.R D.C.Q (D.coefficient S) ρ D.P.span D.depth
    (D.coefficient_pos S).le hw.1.1 hw.1.2
  refine ⟨C,hC,?_⟩
  intro k hk A Z u s ht hu hs a ha c hc F hf
  let B := Magnet.mk k S.M A Z u
  let ψ := B.register D.C.D D.P.R s
  have hre : |s| = 1 := (abs_eq zero_le_one).mpr hs
  obtain ⟨hr,hm⟩ := physical_arrival D S K V hl k hk A Z u s ht hu hre
  have hm' := hm hp
  have h₀ := narrow_fit hb ha
  have hz : (D.narrow a ha).bendBand S ρ h l := hw
  have h₁ := bent_charges h₀ hk ht hu hc hz
  have h₂ := admissible_bend h₀ hk ht hu hc
  have hy := hh c F k _ hc.2.1 hc.2.2.1 h₂ le_rfl hf s hs
  refine ⟨landing_exists hr hm' F hc.2.2.1,?_⟩
  intro μ hμ α hα β hβ _ δ r b hδ _ hlo hhi
  have hw₁ := landing_lower hr hm' hμ hα hβ
  have hw₂ := landing_upper hr hm' hμ hα hβ
  have h₃ := (hy (ψ α + D.labelError V) (ψ β - D.labelError V) δ hδ).1
  have h₄ := (hy (ψ α - D.labelError V) (ψ β + D.labelError V) δ hδ).2.2
  rw [add_assoc, sub_sub] at h₃
  rw [sub_sub, add_assoc] at h₄
  constructor
  · have hh' := h₃.trans hw₁
    refine le_trans (sub_le_sub ?_ le_rfl) hlo
    exact (sub_le_sub le_rfl (add_le_add h₁ le_rfl)).trans hh'
  · have hh' := hw₂.trans h₄
    exact hhi.trans (add_le_add (hh'.trans (add_le_add le_rfl (add_le_add h₁ le_rfl))) le_rfl)

end Fusion.Geometry
