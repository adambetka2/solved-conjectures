module

public import Fusion.Geometry.ResidualFlow

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}
variable {f g : ℝ → ℝ} {e d : ℝ}
variable {V : Flow c}

theorem signed_balance (hj : j ∈ Icc O.lo O.hi) (hc : O.matched j c)
    (hv : Island.transverse V ζ) (hs : F.movingSteady O.k (O.drive j).θ V)
    (hy : y ∈ O.extent) (he : |e| = 1) :
    e*(bentInput c O.k (fun u v => O.compensated j y (u*v))-
      F.output (carried (O.compensated j y))) ≤ O.residualRate c ζ*F.weighted := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨f,hf,hr⟩ := grade_test hj hy he (half_pos hδ)
  have hg := compensated_cont hj y
  have ha : Continuous (fun x => f (sampleLabel c O.k x)) := hf.smooth.continuous.comp (label_continuous c O.k)
  have hb := hg.comp (label_continuous c O.k)
  have h₁ : e*bentInput c O.k (fun u v => O.compensated j y (u*v)) ≤
      bentInput c O.k (fun u v => f (u*v))+δ/2 := by
    have hu := c.incident_compare (continuous_const.mul hb) (ha.add (continuous_const (y := δ/2)))
      (fun x hx => show e*O.compensated j y (sampleLabel c O.k x) ≤
          f (sampleLabel c O.k x)+δ/2 from by
        linarith only [(abs_le.mp (hr _ (raw_cap hj hc hx))).1])
    change c.incident (fun x => e*O.compensated j y (sampleLabel c O.k x)) ≤
      c.incident (fun x => f (sampleLabel c O.k x)+δ/2) at hu
    rw [c.incident_scale,c.incident_add ha continuous_const,c.incident_const] at hu
    exact hu
  have h₂ : F.output (carried f) ≤ e*F.output (carried (O.compensated j y))+δ/2 := by
    have hw : Continuous (e • carried (O.compensated j y)) :=
      continuous_const.mul (hg.comp (continuous_fst.mul continuous_snd))
    have hu := F.output_compare (carried_smooth hf.smooth).continuous
      (hw.add (continuous_const (y := δ/2))) (fun u v hu hv =>
        show f (u*v) ≤ e*O.compensated j y (u*v)+δ/2 from by
          linarith only [(abs_le.mp (hr _ (label_cap hc hu hv))).2])
    rw [F.output_add hw continuous_const,F.output_scale,F.moving_const hs] at hu
    exact hu
  linarith only [h₁,h₂,residual_balance hj hc hv hs hf]

theorem compensated_balance (hj : j ∈ Icc O.lo O.hi) (hc : O.matched j c)
    (hv : Island.transverse V ζ) (hs : F.movingSteady O.k (O.drive j).θ V)
    (hy : y ∈ O.extent) :
    |bentInput c O.k (fun u v => O.compensated j y (u*v))-
      F.output (carried (O.compensated j y))| ≤ O.residualRate c ζ*F.weighted := by
  rw [abs_le]
  exact ⟨by linarith only [signed_balance hj hc hv hs hy (e := -1) (by norm_num)],
    by simpa using signed_balance hj hc hv hs hy abs_one⟩

end Fusion.Geometry.Optic
