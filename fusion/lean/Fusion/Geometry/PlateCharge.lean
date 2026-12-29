module

public import Fusion.Geometry.PlateRun
public import Fusion.Geometry.ThermalBudget

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open Strip

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}
variable {d q l D a α K β₀ w₀ : ℝ}
variable {Y y₀ y₁ τ C : ℝ} {μ : Landing c} {g H H' : ℝ → ℝ}
variable {B : FlightBox} {E M V : ℝ}

def expense (B : FlightBox) (D : ℝ) :=
  5+D/4+12*driftCost B*D+2/B.R^4*B.K^2*D

theorem expense_pos (B : FlightBox) (hD : 0 < D) : 0 < expense B D := by
  have := B.span
  have := drift_nonneg B
  unfold expense
  positivity

variable (p : O.sample B j β V ω c F μ g)

include p

theorem sample.reserve (hD : 0 < D) (hd : reserves B D) :
    F.weighted ≤ D/β ∧ 1-load F.plus ≤ D/β := by
  obtain ⟨hl,hu⟩ := hd _ _ _ _ _ _ p.inlet.1 p.turn
  have he := div_le_div_of_nonneg_left hD.le p.positive p.above
  exact ⟨((le_div_iff₀' p.fast).mpr hl).trans he,((le_div_iff₀' p.fast).mpr hu).trans he⟩

theorem sample.leg_charge :
    (2*(1/β)+15*O.Δ/(6*O.H.R))*load F.plus ≤ 5/β := by
  have ht := F.moving_total p.turn.2.2.2
  have hb := p.positive
  have hr := O.H.span
  have hh := O.clear
  refine (mul_le_of_le_one_right (by positivity) (captured ht)).trans ?_
  field_simp
  linarith only [p.contact,hr]

theorem sample.drive_charge (hD : 0 < D) (hd : reserves B D) :
    1/O.H.R^2*F.hingeCost O.k |ω| ≤ 2*driftCost B*(D/β) := by
  have hh := advective_le p.inlet.1 p.turn.2.2.1
  have hw : 0 ≤ F.weighted := integral_nonneg (fun _ => by positivity)
  have he : 1/O.H.R^2*F.hingeCost O.k |ω| = 2*advective c O.k ω*F.weighted := by
    obtain ⟨hr,hq,_⟩ := geometry p.matchCell
    rw [Flux.hingeCost,advective,hr,hq]
    ring
  rw [he]
  exact mul_le_mul (by gcongr) (p.reserve hD hd).1 hw (mul_nonneg (by norm_num) (drift_nonneg B))

theorem sample.charge (hD : 0 < D) (hd : reserves B D) (hy : y ∈ O.extent) :
    O.physicalError F |ω| (1/β)+O.slopeFactor j y*F.hingeCost O.k |ω| ≤ expense B D/β := by
  have hr := O.H.span
  have ht := p.positive
  have hw : 0 ≤ F.weighted := integral_nonneg (fun _ => by positivity)
  have hj : 0 ≤ F.hingeCost O.k |ω| := by unfold Flux.hingeCost; positivity
  have hk : O.slopeFactor j y ≤ 1/O.H.R^2 := by
    refine (slope_range p.mem hy).2.trans (one_div_le_one_div_of_le (by positivity) ?_)
    linarith only [sq_nonneg O.H.R]
  obtain ⟨hl,hu⟩ := p.reserve hD hd
  have ha := c.layer
  have he : 2/O.H.R^4*c.a^2*F.weighted ≤ 2/O.H.R^4*B.K^2*(D/β) := by
    have := p.inlet.1.2.2.1
    gcongr
  rw [physicalError,expense,← p.span]
  linear_combination p.leg_charge + 6*p.drive_charge hD hd +
    mul_le_mul_of_nonneg_right hk hj + hu/4 + he

end Fusion.Geometry.Optic
