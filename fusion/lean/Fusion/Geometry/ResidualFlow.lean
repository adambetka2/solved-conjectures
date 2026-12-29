module

public import Fusion.Geometry.GradeCover

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}
variable {f g : ℝ → ℝ} {e d : ℝ}
variable {V : Flow c}

theorem label_cap (hc : O.matched j c) (hx : |x| ≤ c.R) (hy : |y| ≤ c.Q) :
    |x*y| ≤ O.H.R^2 := by
  obtain ⟨hr,hq,_⟩ := geometry hc
  rw [hr] at hx
  rw [hq] at hy
  rw [abs_mul,sq]
  exact mul_le_mul hx hy (abs_nonneg _) O.H.span.le

theorem raw_cap (hj : j ∈ Icc O.lo O.hi) (hc : O.matched j c)
    (hx : |x-c.d| ≤ c.w+c.b) : |sampleLabel c O.k x| ≤ O.H.R^2 := by
  obtain ⟨ha,hb⟩ := (show Island.admissible c O.k (O.drive j).θ from
    Rig.admissible (ready hj hc)).2.2.2 x hx
  exact label_cap hc ha hb

def residualRate (O : Optic) (c : Cell) (ζ : ℝ) :=
  (5/O.H.R^2)*(ζ+4*O.k^2*c.a^2)+(2/O.H.R^4)*c.a^2

theorem residual_flow (hj : j ∈ Icc O.lo O.hi) (hc : O.matched j c)
    (hv : Island.transverse V ζ) (hf : O.residualTest f) (z : Rect c) :
    -(O.residualRate c ζ)*(z.1.val^2+z.2.val^2) ≤ moving O.k (O.drive j).θ V (carried f) z := by
  have ha : Island.admissible c O.k (O.drive j).θ := Rig.admissible (ready hj hc)
  have hr := O.H.span
  have hx := label_cap hc (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)
  have hm := current_abs O.k hv z
  have hu := mul_le_mul hm (hf.first _ hx) (abs_nonneg _) ((abs_nonneg _).trans hm)
  rw [← abs_mul] at hu
  have hl := mul_le_mul_of_nonneg_left (hf.second _ hx) (transfer_nonneg ha z)
  have ht := mul_le_mul_of_nonneg_right (transfer_range ha z).2 (by positivity : 0 ≤ 2/O.H.R^4)
  rw [carried_run _ _ _ hf.smooth,residualRate]
  change _ ≤ Island.current O.k V z*deriv f _+transfer O.k z*deriv (deriv f) _
  linarith only [(abs_le.mp hu).1,hl,ht]

theorem residual_balance (hj : j ∈ Icc O.lo O.hi) (hc : O.matched j c)
    (hv : Island.transverse V ζ) (hs : F.movingSteady O.k (O.drive j).θ V)
    (hf : O.residualTest f) :
    bentInput c O.k (fun x y => f (x*y)) ≤ F.output (carried f)+O.residualRate c ζ*F.weighted := by
  obtain ⟨hi,he⟩ := hs (carried f) (carried_smooth hf.smooth)
  have h := integral_mono (F.weighted_integrable.const_mul (-(O.residualRate c ζ))) hi
    (residual_flow hj hc hv hf)
  rw [integral_const_mul] at h
  rw [he]
  change bentInput c O.k (fun x y => f (x*y)) ≤ bentInput c O.k (fun x y => f (x*y))+_+_
  change -(O.residualRate c ζ)*F.weighted ≤ _ at h
  linarith only [h]

end Fusion.Geometry.Optic
