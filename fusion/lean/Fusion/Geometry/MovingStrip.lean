module

public import Fusion.Geometry.MovingFocus
public import Fusion.Geometry.MovingPanel
public import Fusion.Transport.ShearBounds

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

namespace Hardware

variable {S : Section} {D : Hardware} {X : CoilLine} {K V k ξ u a ζ ν l s C : ℝ} {c : Cell}

theorem moving_strip (hr : D.peakRange S X K V) (hl : D.sheltered S X K l)
    (hs : 0 < s) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (h₁ : shearLower D.P.R D.C.Q (D.coefficient S) ν l s (1/S.M) C₁)
    (h₂ : ∀ δ p, 0 < δ → δ ≤ 1 → ∃ C₂, 0 < C₂ ∧
      shearInterior D.P.R D.C.Q (D.coefficient S) ν l s (1/S.M) δ p C₂) :
    D.movingLower S X K V ν s := by
  intro v hv hcase
  let δ := if D.P.p = 0 then 1 else min 1 ((1+S.M)*v/(2*D.P.w))
  have hm := hr.1.1
  have hw := D.P.width.trans_le hr.2.2.2.2.1
  have hd : δ ∈ Ioc 0 1 := by
    unfold δ
    split
    · exact ⟨zero_lt_one,le_rfl⟩
    · next hz =>
        have hv' := hcase.resolve_right hz
        exact ⟨by positivity,min_le_left _ _⟩
  have hδ (hz : D.P.p ≠ 0) : δ*D.P.w ≤ (1+S.M)*v/2 := by
    unfold δ
    rw [ite_eq_right hz]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hw.le).trans (le_of_eq (by field_simp))
  obtain ⟨C₂,hC₂,h₂'⟩ := h₂ δ D.P.p hd.1 hd.2
  have hC : 0 < max C₁ C₂ := hC₁.trans_le (le_max_left _ _)
  have hA := (peak_slope hr).1
  have hR := D.P.span
  obtain ⟨B,h₀,hB,hh,hgo⟩ := scale_window S.M hR D.depth (half_pos hA) hC (mul_pos hd.1 hw)
  let g := if D.P.p = 0 then s / 32 else s * (δ / (64 * (D.P.p + 1 : ℝ)))
  have he : D.hotRate S K V s v = g * (√(D.P.R * D.lowerSlope S K V / 2) / D.P.w) := by
    by_cases hp : D.P.p = 0 <;> simp [hotRate,g,δ,hp]
  refine ⟨?_,B,h₀,hB,hh,?_⟩
  · have := hd.1
    have hg : 0 < g := by unfold g; split <;> positivity
    rw [he]
    positivity
  intro k hk ξ u hξ hu h hh' hv' a ha ζ hζ hₐ c F hf μ hμ
  let H := D.lowerSlope S K V/2*h
  obtain ⟨hH,hH',ha',hw'⟩ := hgo h hh' _ hₐ
  obtain ⟨_,he',hR',_⟩ := flow_admissible hr hk hξ hu hf.1
  have hc : max C₁ C₂ * (c.a+c.R*ζ) ≤ H := by
    rw [he',hR']
    exact (mul_le_mul_of_nonneg_left (cross_width hζ _ _ _ hR.le) hC.le).trans ha'
  obtain ⟨z,hz,hz'⟩ := moving_focus hr hl hd hδ h₁ h₂' hk hξ hu hv hv' hf hH hH' hc hw'
  obtain ⟨y,hy,hy'⟩ := spot_arrival hr hk hξ hu (Or.inl rfl) hμ hz
  rw [show D.lowerSlope S K V * h / 2 = H by unfold H; ring] at hy'
  refine ⟨y,hy,le_trans ?_ (hz'.trans hy')⟩
  change D.hotRate S K V s v * √h ≤ g * (√(D.P.R * H) / D.P.w)
  rw [he,show D.P.R * H = D.P.R * D.lowerSlope S K V / 2 * h by unfold H; ring,
    sqrt_mul (by positivity)]
  exact le_of_eq (by ring)

end Hardware

theorem moving_peak : MovingPeakTarget := by
  intro D S X K V hr ν hν
  obtain ⟨l,hl,hp⟩ := hr.2.2.2.2.2
  obtain ⟨s,C,hs,hC,hU,hL⟩ := shear_bounds D.P.R D.C.Q (D.coefficient S) ν l
    D.P.span D.depth (D.coefficient_pos S).le hν hl
  obtain ⟨⟨C₁,hC₁,h₁⟩,h₂⟩ := hL _ (Hardware.tilt_factor hr.1.1).1
  obtain ⟨a₁,ha₁,hpanel⟩ := Hardware.moving_panel hr hp hs hC hU
  obtain ⟨h₃,h₄⟩ := Hardware.moving_windows hr hp hC hU
  exact ⟨fun _ hk _ _ hξ hu => Hardware.operating_flow hr hν hk hξ hu,
    s,a₁,hs,ha₁,hpanel,h₃,Hardware.moving_strip hr hp hs.1 hC₁ h₁ h₂,h₄⟩

end Fusion.Geometry
