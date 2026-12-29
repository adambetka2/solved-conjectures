module

public import Fusion.Geometry.FocusDepth

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport

theorem Hardware.lower_strips {S : Section} {D : Hardware} {X : CoilLine} {K V ρ s : ℝ}
    (hr : D.peakRange S X K V) (hp : D.peakInput S X K ρ s)
    (hρ : ρ ∈ Ioc 0 (D.P.R*D.C.Q)) (hs : s ∈ Ioc 0 (1/4)) : D.lowerStrips S X K V s := by
  intro v hv hcase
  let A := D.lowerSlope S K V
  let δ₀ := min 1 ((1 + S.M) * v / (2 * D.P.w))
  let δ := if D.P.p = 0 then 1 else δ₀
  let g := if D.P.p = 0 then s / 32 else s * (δ / (64 * (D.P.p + 1 : ℝ)))
  have hA : 0 < A := (peak_slope hr).1
  have hw := D.P.width.trans_le hr.2.2.2.2.1
  have hm := hr.1.1
  have hR := D.P.span
  have hs₀ := hs.1
  have hd : δ ∈ Ioc 0 1 := by
    unfold δ
    split
    · exact ⟨zero_lt_one,le_rfl⟩
    · next hz =>
        have hv' := hcase.resolve_right hz
        exact ⟨by unfold δ₀; positivity,min_le_left _ _⟩
  have hd₀ := hd.1
  have hg : 0 < g := by unfold g; split <;> positivity
  have hrate : D.hotRate S K V s v = g * (√(D.P.R * A / 2) / D.P.w) := by
    unfold hotRate g δ δ₀ A
    by_cases h : D.P.p = 0 <;> simp [h]
  obtain ⟨C,hC,hl⟩ := outlet_spot hm hρ hs hd
  obtain ⟨B,h₀,hB,hh,hgo⟩ := scale_window S.M hR D.depth (half_pos hA) hC (mul_pos hd.1 hw)
  refine ⟨by rw [hrate]; positivity,B,h₀,hB,hh,?_⟩
  intro k hk ξ u hξ hu hv' h hh' a ha hₐ c F hf μ hμ
  let H := A/2*h
  obtain ⟨had,he,hR',hQ',hm',hw',hb',hp'⟩ := flow_admissible hr hk hξ hu hf.1
  obtain ⟨hH,hH',ha',hw''⟩ := hgo h hh' a hₐ
  rw [← he] at ha'
  rw [← hw'] at hw''
  have hδ : (if D.P.p = 0 then 0 else δ*c.w) ≤ (1+S.M)*v/2 := by
    split
    · positivity
    · next hz =>
        rw [hw',show δ = δ₀ from ite_eq_right hz]
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hw.le).trans (le_of_eq (by field_simp))
  obtain ⟨z,hz,hn,hy⟩ := focus_sample hr hp hρ.1 hk hξ hu hf hv hv' hδ H
  have hbw : c.b ≤ c.w := by rw [hb',hw']; exact hr.2.2.2.2.1
  have hm₀ := hl c F k hR' hQ' hm' hp' hbw had hf.2 H hH hH' ha' hw'' z hz hn
  obtain ⟨y,hy',hyw⟩ := spot_arrival hr hk hξ hu (Or.inl rfl) hμ hy
  rw [show D.lowerSlope S K V * h / 2 = H by unfold H A; ring] at hyw
  refine ⟨y,hy',le_trans ?_ (hm₀.trans hyw)⟩
  change D.hotRate S K V s v * √h ≤ g * (√(D.P.R * H) / c.w)
  rw [hrate,hw',show D.P.R * H = D.P.R * A / 2 * h by unfold H; ring,
    sqrt_mul (by positivity)]
  exact le_of_eq (by ring)

theorem peak_transfer : PeakTarget := by
  intro D S X K V hr
  obtain ⟨ρ,s,hρ,hs,hp⟩ := Hardware.input_reserve hr
  obtain ⟨a₁,ha₁,hpanel⟩ := Hardware.panel_reserve hr hp hs
  exact ⟨fun _ hk _ _ hξ hu => Hardware.peak_flow hr hk hξ hu,s,a₁,hs,ha₁,hpanel,
    Hardware.upper_strips hr,Hardware.lower_strips hr hp hρ hs⟩

end Fusion.Geometry
