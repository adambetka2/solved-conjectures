module

public import Fusion.Geometry.FinitePilot
public import Fusion.Geometry.DirectBounds
public import Fusion.Transport.DriftRange

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Deployment

open Set Real Transport Island

open MeasureTheory CellTest Flight Strip Pilot

variable {c : Cell} {T : Rig} {F : Flux c} {v : Flow c} {p : Trial T}
    {k θ β u ω j y : ℝ}

theorem field_valid (hβ : β ∈ Icc (40:ℝ) 50) (u : ℝ) : (field β u).valid :=
  ⟨abs_one,le_trans (by norm_num : (0:ℝ) ≤ 40) hβ.1,by norm_num [field],by norm_num [field]⟩

theorem drive_net (hu : |u| ≤ 1) (β : ℝ) : (field β u).net ≤ 65/64 := by
  change |u|+1/64 ≤ 65/64
  linarith only [hu]

theorem layer_small (hr : c.reversalRange k θ) : c.a^2 ≤ c.R^2/10000 := by
  linarith only [pow_le_pow_left₀ c.layer.le hr.2.2.2.1 2]

theorem shear_small (ha : admissible c k θ) (hr : c.reversalRange k θ) :
    shearCap c k θ ≤ 3/25 := by
  have hk := ha.1
  have hp := c.span
  refine (min_le_left _ _).trans ?_
  rw [Cell.diameterSq,hr.1]
  linarith only [pow_le_pow_left₀ (by positivity) hr.2.1 2,hr.2.2.1]

theorem force_small (ha : admissible c k θ) (hr : c.reversalRange k θ)
    (hu : |u| ≤ 1) (β : ℝ) : Margins.force c (field β u) k c.R ≤ 51*c.R/50 := by
  have hh := Cell.reversal_alpha ha hr
  rw [Margins.force,hr.1]
  linarith only [mul_le_mul_of_nonneg_right hh c.span.le,
    mul_le_mul_of_nonneg_right (drive_net hu β) c.span.le,c.span]

theorem cost_small (ha : admissible c k θ) (hr : c.reversalRange k θ)
    (hu : |u| ≤ 1) (β : ℝ) : (field β u).cost c k θ ≤ 151/50 := by
  have hh := Cell.reversal_alpha ha hr
  have hs : k^2*c.a^2+shearCap c k θ ≤ 2 := by linarith only [hh,shear_small ha hr]
  have hp := c.span
  have he : reach c (field β u).e = c.R := by simp [reach,field]
  rw [DriveRange.cost,max_eq_left hs,spreadCost,hr.1,he]
  change 2+(c.a^2+c.R*c.R*((field β u).net+4*(k^2*c.a^2)))/c.R^2 ≤ 151/50
  rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith only [layer_small hr,mul_le_mul_of_nonneg_right (drive_net hu β) (sq_nonneg c.R),
    mul_le_mul_of_nonneg_right hh (sq_nonneg c.R),sq_nonneg c.R]

theorem floor_large (ha : admissible c k θ) (hr : c.reversalRange k θ)
    (hβ : β ∈ Icc (40:ℝ) 50) (u : ℝ) : (β-1)*(23/25) ≤ (field β u).floorRate c k θ :=
  mul_le_mul_of_nonneg_left (Cell.reversal_gain ha hr) (by linarith only [hβ.1])

end Fusion.Geometry.Deployment
