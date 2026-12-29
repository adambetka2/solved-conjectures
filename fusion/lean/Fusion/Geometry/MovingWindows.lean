module

public import Fusion.Geometry.MovingFlow
public import Fusion.Geometry.CoolStrip

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Hardware

open Set Real Transport Island

variable {S : Section} {D : Hardware} {X : CoilLine} {K V k ξ u a ζ ν l s C : ℝ} {c : Cell}

theorem tilt_factor (hm : 0 < S.M) :
    1 ≤ 1 / S.M ∧ 1 ≤ S.M * (1 / S.M)^2 := by
  have hh := (one_le_div hm).mpr S.small.le
  exact ⟨hh,by rw [show S.M * (1 / S.M)^2 = 1 / S.M by field_simp]; exact hh⟩

theorem moving_windows (hr : D.peakRange S X K V) (hl : D.sheltered S X K l)
    (hC : 0 < C) (ht : shearUpper D.P.R D.C.Q (D.coefficient S) ν l s C) :
    D.movingUpper S X K V ν ∧ D.movingCeiling S X K V ν := by
  let A := D.upperSlope S K V
  have hA : 0 < A := (peak_slope hr).1.trans_le (peak_slope hr).2
  have hm := hr.1.1
  have hw := D.P.width.trans_le hr.2.2.2.2.1
  have hR := D.P.span
  obtain ⟨B,h₀,hB,hh,hgo⟩ := scale_window S.M hR D.depth
    (show 0 < 2 * A by positivity) hC hw
  have law (k : ℝ) (hk : k ∈ Ioc 0 K) (ξ u : ℝ) (hξ : |ξ| ≤ X.U) (hu : |u| ≤ S.I)
      (h : ℝ) (hh' : h ∈ Ioc 0 h₀) (a : ℝ) (ha : 0 < a) (ζ : ℝ) (hζ : 0 ≤ ζ)
      (hₐ : B*(a+D.P.R*ζ) ≤ h) (c : Cell) (F : Flux c) (hf : D.driven S X k ξ u ν a ha ζ c F)
      (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (μ : Landing c) (hμ : D.resolved S X K V k ξ u h σ F μ)
      (y : ℝ) :
      let M := closedMass μ (y-h) (y+h)
      M ≤ D.ceilingRate S K V * √h ∧
      ∀ v, 0 ≤ v → (0 < v ∨ 0 < D.P.p) → X.radius S D.P k + v ≤ |u-ξ-X.offset S D.P k| →
        M ≤ D.coolRate S K V v * h := by
    intro M
    obtain ⟨_,he,hR',hQ',hm',hw',hb',hp'⟩ := flow_admissible hr hk hξ hu hf.1
    obtain ⟨w,hs⟩ := shear_cell hr hl hk hξ hu hf
    obtain ⟨hH,hH',ha',_⟩ := hgo h hh' _ hₐ
    have hc : C*(c.a+c.R*ζ) ≤ 2*A*h := by
      rw [he,hR']
      exact (mul_le_mul_of_nonneg_left (cross_width hζ _ _ _ hR.le) hC.le).trans ha'
    obtain ⟨z,hz⟩ := window_arrival hr hk hξ hu hσ hh'.1 hμ y
    obtain ⟨h₁,h₂,h₃⟩ := (ht c F k _ ζ w hR' hQ' hs).2 σ hσ _ hH hH' hc z
    have hc' : 0 < c.m := hm'.symm ▸ hm
    have hm₁ : c.m ≤ 1 := hm'.symm ▸ S.small.le
    have hw₀ : 0 < c.w := hw'.symm ▸ hw
    constructor
    · let r := √(D.P.R * (2*A*h))
      have hq := tilt_factor hm
      have hw₁ : coversWidth c r (r / c.w) :=
        .inl (by rw [mul_div_cancel₀ _ hw₀.ne'])
      have hr' : 0 < r := sqrt_pos_of_pos (mul_pos hR hH)
      apply hz.trans
      apply (h₃ hc' hm₁ _ _ hq.1 (by rw [hm']; exact hq.2) (div_pos hr' hw₀) hw₁).trans
      rw [ceilingRate,hw',show r = √(2*D.P.R*A)*√h by
        unfold r; rw [← sqrt_mul (by positivity)]; ring_nf]
      unfold A
      exact le_of_eq (by ring)
    intro v hv hcase hv'
    obtain ⟨hedge,hslope⟩ := (fold_clearance hr hk hξ hu hf.1).2 v hv hv'
    apply hz.trans
    by_cases hp : D.P.p = 0
    · have hpos := hcase.resolve_right (not_lt.mpr hp.le)
      apply (h₁ _ hw₀ (show 0 < (1+S.M)*v by positivity) hslope).trans
      rw [hw',coolRate,ite_eq_left hp]
      unfold A
      exact le_of_eq (by ring)
    apply (h₂ hc' hm₁ hw₀ (by rw [hp']; exact Nat.pos_of_ne_zero hp) hedge).trans
    rw [hw',hb',hm',coolRate,ite_eq_right hp]
    unfold A
    exact le_of_eq (by ring)
  constructor
  · intro v hv he
    refine ⟨(upper_strips hr v hv he).1,B,h₀,hB,hh,?_⟩
    intro k hk ξ u hξ hu hz h hw a ha ζ hζ hₐ c F hf σ hσ μ hμ y
    exact (law k hk ξ u hξ hu h hw a ha ζ hζ hₐ c F hf σ hσ μ hμ y).2 v hv he hz
  · refine ⟨?_,B,h₀,hB,hh,?_⟩
    · have : 0 < D.upperSlope S K V := hA
      unfold ceilingRate
      positivity
    intro k hk ξ u hξ hu h hw a ha ζ hζ hₐ c F hf σ hσ μ hμ y
    exact (law k hk ξ u hξ hu h hw a ha ζ hζ hₐ c F hf σ hσ μ hμ y).1

end Fusion.Geometry.Hardware
