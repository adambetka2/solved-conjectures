module

public import Fusion.Geometry.ResidualCharge

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}
variable {f g : ℝ → ℝ} {e d : ℝ}
variable {V : Flow c}

def reference (O : Optic) (j y x : ℝ) := Strip.green (O.linear y) (O.reading j x)

theorem reference_cont (hj : j ∈ Icc O.lo O.hi) (y : ℝ) :
    Continuous (O.reference j y) := (Strip.green_continuous _).comp (reading_cont hj)

theorem reference_bound (O : Optic) (j y x : ℝ) : |O.reference j y x| ≤ 1/4 := by
  obtain ⟨hl,hu⟩ := Strip.green_range (O.uniform_grade.1.2.2 y)
    (O.uniform_grade.1.2.2 (O.foot j x))
  rw [reference,reading,abs_of_nonneg hl]
  exact hu

theorem reference_shift (hj : j ∈ Icc O.lo O.hi) (hc : O.matched j c)
    (hv : Island.transverse V ζ) (hs : F.movingSteady O.k (O.drive j).θ V)
    (hy : y ∈ O.extent) :
    |O.benchMean j c y-F.output (carried (O.reference j y))-
      O.slopeFactor j y*F.hingeShift O.k (O.plate j y)| ≤ O.residualRate c ζ*F.weighted := by
  let t := O.plate j y
  let a := O.slopeFactor j y
  have hh : Continuous (carried (O.reference j y)) :=
    (reference_cont hj y).comp (continuous_fst.mul continuous_snd)
  have he : Continuous (a • exactHinge t) := continuous_const.mul (exact_continuous t)
  have ho : F.output (carried (O.compensated j y)) =
      F.output (carried (O.reference j y))+a*F.output (exactHinge t) := by
    rw [← F.output_scale,← F.output_add hh he]
    rfl
  have hg : Continuous (fun x => O.reference j y (sampleLabel c O.k x)) :=
    (reference_cont hj y).comp (label_continuous c O.k)
  have hk : Continuous (fun x => a*max (sampleLabel c O.k x-t) 0) :=
    continuous_const.mul (((label_continuous c O.k).sub continuous_const).max continuous_const)
  have hi : bentInput c O.k (fun u v => O.compensated j y (u*v)) =
      O.benchMean j c y+a*bentInput c O.k (fun u v => max (u*v-t) 0) := by
    refine (c.incident_add hg hk).trans ?_
    rw [c.incident_scale]
    rfl
  have hu := compensated_balance hj hc hv hs hy
  rw [ho,hi] at hu
  change |_ - _ - a*(F.output (exactHinge t)-bentInput c O.k (fun u v => max (u*v-t) 0))| ≤ _
  convert hu using 2
  ring

end Fusion.Geometry.Optic
