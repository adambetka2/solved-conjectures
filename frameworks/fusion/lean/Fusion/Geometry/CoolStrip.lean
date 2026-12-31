module

public import Fusion.Geometry.SpotScale
public import Fusion.Transport.EdgeStrip
public import Fusion.Transport.TransverseStrip

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Real Transport

variable {S : Section} {D : Hardware} {X : CoilLine} {K V : ℝ}

theorem upper_strips (hr : D.peakRange S X K V) : D.upperStrips S X K V := by
  intro v hv hcase
  let R := D.P.R
  let Q := D.C.Q
  let θ := D.coefficient S
  let A := D.upperSlope S K V
  have hR : 0 < R := D.P.span
  have hQ : 0 < Q := D.depth
  have hθ : 0 ≤ θ := (D.coefficient_pos S).le
  have hA : 0 < A := (peak_slope hr).1.trans_le (peak_slope hr).2
  have hw := D.P.width.trans_le hr.2.2.2.2.1
  have hb := D.P.width
  have hm := hr.1.1
  obtain ⟨C,hC,ht⟩ := transverse_strip R Q θ hR hQ hθ
  let C₀ := max C (Island.blur R Q θ)
  have hc : 0 < C₀ := hC.trans_le (le_max_left _ _)
  obtain ⟨B,h₀,hB,hh,hgo⟩ := scale_window S.M hR hQ
    (show 0 < 2 * A by positivity) hc hw
  refine ⟨?_,B,h₀,hB,hh,?_⟩
  · have := D.P.span
    have := (peak_slope hr).1.trans_le (peak_slope hr).2
    unfold coolRate
    split
    · next hz =>
        have hv' := hcase.resolve_right (not_lt.mpr hz.le)
        positivity
    · positivity
  intro k hk ξ u hξ hu hv' h hh' a ha hₐ c F hf σ hσ μ hμ y
  obtain ⟨had,he,hR',hQ',hm',hw',hb',hp'⟩ := flow_admissible hr hk hξ hu hf.1
  obtain ⟨hH,hH',ha',_⟩ := hgo h hh' a hₐ
  rw [← he] at ha'
  obtain ⟨hl,hu'⟩ := (fold_clearance hr hk hξ hu hf.1).2 v hv hv'
  obtain ⟨z,hz⟩ := window_arrival hr hk hξ hu hσ hh'.1 hμ y
  apply hz.trans
  have hw₀ : 0 < c.w := hw'.symm ▸ hw
  by_cases hp : D.P.p = 0
  · have hpos := hcase.resolve_right (not_lt.mpr hp.le)
    have hC' : C*c.a ≤ 2*A*h :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) c.layer.le).trans ha'
    apply le_trans (ht c F k θ hR' hQ' had le_rfl hf.2 σ hσ _ hH hH' hC' hw₀
      ((1+S.M)*v) (by positivity) hu' z)
    rw [hw',coolRate,ite_eq_left hp]
    unfold R A
    exact le_of_eq (by ring)
  · have hC' : Island.blur R Q θ * c.a ≤ 2*A*h :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) c.layer.le).trans ha'
    apply le_trans (edge_strip R Q θ hR hQ hθ c F k θ hR' hQ' had le_rfl hf.2
      (hm'.symm ▸ hm) (hm'.symm ▸ S.small.le) hw₀ (by rw [hp']; exact Nat.pos_of_ne_zero hp)
      hl σ hσ _ hH hH' hC' z)
    rw [hw',hb',hm',coolRate,ite_eq_right hp]
    unfold R A
    exact le_of_eq (by ring)

end Fusion.Geometry.Hardware
