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

theorem registered_height (hj : j ∈ Icc O.lo O.hi) (hc : O.matched j c)
    (hx : |x| ≤ c.Q) (hz : O.device.reaches 8 (O.field j) 1 x z) :
    z ∈ O.extent ∧ |O.linear z-O.reading j (c.R*x)| ≤ 15*O.Δ/(6*O.H.R) := by
  obtain ⟨_,hb,he⟩ := (Rig.registered (ready hj hc) abs_one).1.2.1 _ _ hz
  change |z| ≤ 3*O.H.R at hb
  have hh : z ∈ O.extent := by simpa only [extent,mem_Icc,neg_mul] using abs_le.mp hb
  have ha := label_cap hc (abs_of_pos c.span).le hx
  have hv := he.trans O.total_error
  change |(O.field j).register (3*O.H.R) O.H.R 1 z-x| ≤ 15*O.Δ at hv
  simp only [Magnet.register,one_mul] at hv
  change |O.plate j z/O.H.R-x| ≤ 15*O.Δ at hv
  have hr := O.H.span
  refine ⟨hh,(reading_cost hj hh ha).trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩
  rw [(geometry hc).1]
  rw [div_sub' hr.ne',abs_div,abs_of_pos hr] at hv
  exact hv

theorem contact_heat (hj : j ∈ Icc O.lo O.hi) (hc : O.matched j c) (hg : O.graded ε g)
    (hy : y ∈ O.extent) (hx : |x| ≤ c.Q) (hz : O.device.reaches 8 (O.field j) 1 x z) :
    |Strip.green (g y) (g z)-Strip.green (O.linear y) (O.reading j (c.R*x))| ≤
      2*ε+15*O.Δ/(6*O.H.R) := by
  obtain ⟨hh,he⟩ := registered_height hj hc hx hz
  refine (abs_sub_le _ (Strip.green (O.linear y) (g z)) _).trans ?_
  have h₁ := (Strip.green_displacement (hg.1.2.2 z) (g y) (O.linear y)).trans
    (hg.2.2.2 y hy)
  have h₂ := (Strip.green_cost (O.uniform_grade.1.2.2 y) (g z) (O.reading j (c.R*x))).trans
    ((abs_sub_le _ (O.linear z) _).trans (add_le_add (hg.2.2.2 z hh) he))
  linarith only [h₁,h₂]

end Fusion.Geometry.Optic
