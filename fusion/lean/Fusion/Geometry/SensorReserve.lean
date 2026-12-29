module

public import Fusion.Geometry.PlateReserve
public import Fusion.Geometry.Triplet
public import Fusion.Geometry.Sensitivity

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Filter Topology Real

theorem Section.sensor_reserve {S : Section} {J H w : ℝ} (hm : 0 < S.M)
    (hW : 0 < spanPhase S.M J H) (hw : 0 < w) :
    ∃ ζ ω K : ℝ, 0 < ζ ∧ 0 < ω ∧ 0 < K ∧
      ∀ k ∈ Ioc 0 K, ∀ X : Access, X.J = J → X.H = H → X.total ≤ ζ →
        S.calibrated X k ∧ S.turnedError X k ∈ Icc 0 w ∧
        (ζ / 2 ≤ X.N → S.collision X k 0 S.T) ∧
        (X.N ≤ ω * k ^ 2 → S.threeError X k ∈ Icc 0 w) := by
  let W := spanPhase S.M J H
  let t := (1 - S.M) * S.T
  let ζ := min (w / 4) (w / (2 * multiplier S.M))
  let ω := w * gain S.M * W ^ 2 / (16 * (offsetGain S.M + 1))
  have hg := S.gain_pos
  have ha := S.multiplier_pos
  have ho := S.offset_pos
  have hw' : 0 < W := hW
  have hz : 0 < ζ := by unfold ζ; positivity
  have hω : 0 < ω := by unfold ω; positivity
  have h₁ : ∀ᶠ k in 𝓝 (0 : ℝ), 2 * k * (W + S.phaseCap) < 1 / 2 :=
    Hardware.at_zero (by fun_prop) (by fun_prop) (by norm_num)
  have h₂ : ∀ᶠ k in 𝓝 (0 : ℝ), k ^ 2 * S.phaseCap ^ 3 / 3 < w / 2 :=
    Hardware.at_zero (by fun_prop) (by fun_prop) (by simpa using half_pos hw)
  have h₃ : ∀ᶠ k in 𝓝 (0 : ℝ), gain S.M * k ^ 2 * (t ^ 3 / 3 + t * W ^ 2) < ζ / 2 :=
    Hardware.at_zero (by fun_prop) (by fun_prop) (by simpa using half_pos hz)
  obtain ⟨ε,he,ht⟩ := Metric.eventually_nhds_iff.mp (h₁.and (h₂.and h₃))
  refine ⟨ζ,ω,ε/2,hz,hω,by positivity,?_⟩
  intro k hk X hJ hH hx
  have hk' := hk.1
  obtain ⟨h₄,h₅,h₆⟩ := ht (y := k) (by rw [Real.dist_eq, sub_zero,abs_of_pos hk']; linarith [hk.2])
  have hs : S.span X = W := by rw [span,hJ,hH]
  have hc : S.calibrated X k := ⟨hk',hm,by rw [hs]; exact h₄.le⟩
  have hr := sensor_rotation S X k hc
  refine ⟨hc,?_,?_,?_⟩
  · obtain ⟨hl,hu,_⟩ := hr.2.1 _ rfl
    have hu' : √(1 + S.M ^ 2) ≤ 2 := by
      rw [sqrt_le_iff]
      constructor <;> nlinarith [S.small]
    have hn : 0 ≤ X.total := add_nonneg X.shared X.localNoise
    exact ⟨hl,hu.trans (by linarith [mul_le_mul_of_nonneg_right hu' hn,show ζ ≤ w/4 from min_le_left _ _])⟩
  · intro hn
    apply Section.hidden_normal hc
    unfold cubicNoise
    rw [hs]
    exact h₆.le.trans hn
  · intro hn
    obtain ⟨hl,hu,_⟩ := hr.2.2 (hs.symm ▸ hw' : 0 < S.span X) _ rfl
    have h₇ := (le_div_iff₀ (by positivity : 0 < 2 * multiplier S.M)).mp
      (hx.trans (min_le_right _ _))
    have h₈ : (offsetGain S.M + 1) * (8 * X.N) / (gain S.M * (k * W) ^ 2) ≤ w/2 := by
      rw [div_le_iff₀ (by positivity)]
      apply le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 8)) (by positivity))
      unfold ω
      apply le_of_eq
      field_simp
      ring
    rw [hs] at hu
    exact ⟨hl, by linarith⟩

end Fusion.Geometry
