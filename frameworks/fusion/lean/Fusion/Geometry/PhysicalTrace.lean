module

public import Fusion.Geometry.GradeOutput
public import Fusion.Geometry.GradeContact

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}
variable {f g : ℝ → ℝ} {e d : ℝ}
variable {V : Flow c}

variable {μ : Landing c}

def plateTest (O : Optic) (j y : ℝ) (c : Cell) (v : ℝ) :=
  O.reference j y (c.R*c.Q*(2*v-1))

theorem plate_coordinate (O : Optic) (j y : ℝ) (c : Cell) (x : ℝ) :
    O.plateTest j y c (Strip.part c.Q x) = O.reference j y (c.R*x) := by
  have := c.depth
  unfold plateTest Strip.part
  congr 1
  field_simp
  ring

theorem plate_missed (O : Optic) (j y : ℝ) (ht : F.total = 1) :
    |trace F.plus (fun z => O.plateTest j y c (Strip.part c.Q z))-
      F.output (carried (O.reference j y))| ≤ (1-load F.plus)/4 := by
  have he : Strip.observed F (O.plateTest j y c) = F.output (carried (O.reference j y)) := by
    unfold Strip.observed
    congr 2
    funext x
    unfold plateTest Strip.part
    congr 1
    have := c.span
    have := c.depth
    field_simp
    ring
  rw [← he,div_eq_inv_mul]
  simpa only [one_div] using Strip.missed_cost (f := O.plateTest j y c) (M := 1/4) F ht
    (fun x _ => O.reference_bound j y _)

theorem plate_trace (hj : j ∈ Icc O.lo O.hi) (hc : O.matched j c)
    (hμ : O.device.lands 8 (O.field j) 1 F μ) (hg : O.graded ε g) (hy : y ∈ O.extent) :
    |heat μ g y-trace F.plus (fun z => O.plateTest j y c (Strip.part c.Q z))| ≤
      (2*ε+15*O.Δ/(6*O.H.R))*load F.plus := by
  have h : (O.rig j c).D.lands 8 (O.rig j c).E.B 1 F μ := hμ
  have hf : Continuous (O.plateTest j y c) :=
    (reference_cont hj y).comp (show Continuous (fun v => c.R*c.Q*(2*v-1)) from by fun_prop)
  have hi : Integrable (fun z : Segment c.Q × ℝ => O.plateTest j y c (Strip.part c.Q z.1.val))
      (μ : Measure (Segment c.Q × ℝ)) := by
    refine Integrable.of_bound (hf.comp (by unfold Strip.part; fun_prop)).aestronglyMeasurable
      (1/4) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact O.reference_bound j y _
  have hb (x : ℝ) (hx : x ∈ Icc 0 1) : |Strip.green (g y) x| ≤ 1/4 := by
    obtain ⟨hl,hu⟩ := Strip.green_range (hg.1.2.2 y) hx
    rwa [abs_of_nonneg hl]
  have hw := Strip.meter_integral μ hg.1 (Strip.green_continuous (g y)) hb
  have hm : trace F.plus (fun z => O.plateTest j y c (Strip.part c.Q z)) =
      ∫ z : Segment c.Q × ℝ, O.plateTest j y c (Strip.part c.Q z.1.val) ∂(μ : Measure (Segment c.Q × ℝ)) :=
    Strip.landing_trace (T := O.rig j c) h hf
  have he : load μ = load F.plus := (Strip.collected (T := O.rig j c) h).2
  unfold heat Strip.temperature Strip.deposit
  rw [hm,← integral_sub hw hi,← Real.norm_eq_abs,← he]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hμ.2] with z hz
  rw [Real.norm_eq_abs,plate_coordinate]
  exact contact_heat hj hc hg hy (abs_le.mpr z.1.property) hz

end Fusion.Geometry.Optic
