module

public import Fusion.Transport.InverseProbe

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry Set Filter Topology CellTest

variable {S : Cell} {F : Flux S} {k θ A b c L U h w r ξ m ω η : ℝ} {v : Flow S}

theorem Island.drive_span (ha : Island.admissible S k θ) (ω : ℝ) (z : Rect S) :
    min (ω/S.factor θ) ω ≤ ω*strength k θ z.1 z.2 ∧
      ω*strength k θ z.1 z.2 ≤ max (ω/S.factor θ) ω := by
  obtain ⟨_,_,hl,hu⟩ := metric_range ha.1.le ha.2.1 ha.2.2.1
    (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)
  rw [div_eq_mul_one_div]
  rcases le_total 0 ω with h|h
  · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hl h),
      (mul_le_of_le_one_right h hu).trans (le_max_right _ _)⟩
  exact ⟨le_trans (min_le_right _ _) (by simpa using mul_le_mul_of_nonpos_left hu h),
    (mul_le_mul_of_nonpos_left hl h).trans (le_max_left _ _)⟩

theorem Island.drive_sector (ha : Island.admissible S k θ) (hv : guideError k θ v ω η) :
    sector k v (lowerDrive S k θ ω η) (upperDrive S k θ ω η) := by
  have hh := height_positive ha
  have hn := hv.1
  have hp := S.layer
  have hl : 0 ≤ (η+4*k^2*S.a^2)/(S.a^2*(1-curvature k S.R S.Q)) := by positivity
  have hu : 0 ≤ η/(S.a^2*(1-curvature k S.R S.Q)) := by positivity
  constructor
  · exact (sub_le_self _ hl).trans ((div_le_div_of_nonneg_right
      min_le_max (sq_nonneg _)).trans (le_add_of_nonneg_right hu))
  intro z
  have hm := norm_nonnegative (metric_range ha.1.le ha.2.1 ha.2.2.1
    (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)).1
  obtain ⟨h₁,h₂⟩ := drive_span ha ω z
  have h₃ := mul_le_mul_of_nonneg_right h₁ hm
  have h₄ := mul_le_mul_of_nonneg_right h₂ hm
  have hd := (transfer_range ha z).1
  have h₅ := mul_le_mul_of_nonneg_left hd hl
  have h₆ := mul_le_mul_of_nonneg_left hd hu
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)] at h₅ h₆
  have he (t : ℝ) : t/S.a^2*transfer k z = t*Geometry.normSq k z.1 z.2 := by
    rw [transfer,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have hs : (z.1.val+z.2.val)^2 ≤ 2*(z.1.val^2+z.2.val^2) := by
    linarith only [sq_nonneg (z.1.val-z.2.val)]
  obtain ⟨h₇,h₈⟩ := abs_le.mp (hv.2 z)
  rw [lowerDrive,upperDrive,sub_mul,add_mul,he,he]
  change _ ≤ across v z-2*k^2*S.a^2*(z.1.val+z.2.val)^2 ∧
    across v z-2*k^2*S.a^2*(z.1.val+z.2.val)^2 ≤ _
  constructor
  · linarith only [h₃,h₅,h₇,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ k^2*S.a^2)]
  linarith only [h₄,h₆,h₈,show 0 ≤ k^2*S.a^2*(z.1.val+z.2.val)^2 by positivity]

theorem guide_probe : GuideProbeTarget := by
  intro S F k θ v ω η ha hs hv L U
  have he := drive_sector ha hv
  refine ⟨he,?_⟩
  intro b m ξ _ hm
  have hn : 0 ≤ F.tiltMass k b := integral_nonneg (fun z =>
    mul_nonneg (exp_pos _).le (transfer_nonneg ha z))
  have hh := mul_nonneg (exp_pos (-(S.R*S.Q*|b|))).le hn
  obtain ⟨hl,hu⟩ := Flux.delta_range hs he b
  obtain ⟨h₁,h₂⟩ := abs_le.mp hm
  constructor
  · intro hm'
    by_contra! h
    linarith only [hu,h₂,hm',mul_nonpos_of_nonneg_of_nonpos hh (sub_nonpos.mpr h)]
  intro hm'
  by_contra! h
  linarith only [hl,h₁,hm',mul_nonneg hh (sub_nonneg.mpr h)]

end Fusion.Transport
