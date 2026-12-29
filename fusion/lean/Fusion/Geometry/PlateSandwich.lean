module

public import Fusion.Geometry.PlateCharge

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

def credit (R : ℝ) := 1/(1728*R^2)

theorem credit_pos (hr : 0 < r) : 0 < credit r := by unfold credit; positivity

variable (p : O.sample B j β V ω c F μ g)

include p

theorem sample.hinge_floor (hc : gains B C) (y : ℝ) :
    let r := C*O.scattering V
    r/48*O.fieldMass c (O.plate j y) r ≤ F.hingeShift O.k (O.plate j y)+F.hingeCost O.k |ω| := by
  intro r
  have hh := hc (O.rig j c) V ω F p.inlet.1 (p.speed.trans p.above) p.turn
    (atGrade c (O.plate j y))
  change C*(c.a/√V)/48*bandMass c O.k (atGrade c (O.plate j y)) (C*(c.a/√V)) ≤
    F.hingeShift O.k (cut c (atGrade c (O.plate j y)))+F.hingeCost O.k |ω| at hh
  rw [atGrade_cut,p.thick] at hh
  rw [field_mass]
  exact hh

theorem sample.hinge_ceiling (y : ℝ) :
    let d := magnify B*O.scattering V
    F.hingeShift O.k (O.plate j y) ≤ F.hingeCost O.k |ω|+2*d*envelope c O.k (O.plate j y) d := by
  rw [← p.radius]
  have ha := p.inlet.1
  have ht := p.interval.trans p.above
  have hd := resolution_range ha ht p.turn.2.2.1
  exact (hinge_bounds c F O.k (O.drive j).θ B.Θ |ω| c.a 1 V ω (resolution B c V ω)
    ha.2.2.2.1 ha.2.2.2.2.1 le_rfl ⟨abs_one,p.turn.2.1,le_rfl,p.turn.2.2.2⟩
      hd.1 hd.2 (resolution_scale ha ht p.turn.2.2.1) (O.plate j y)).2.2.2.1

theorem sample.comparison (hy : y ∈ O.extent) :
    |O.benchMean j c y-heat μ g y-O.slopeFactor j y*F.hingeShift O.k (O.plate j y)| ≤
      O.physicalError F |ω| (1/β) :=
  ((plate_temperature O).2 j p.mem).2.2 c p.matchCell _ _ _
    (swirl_transverse p.inlet.1.2.2.2.1 abs_one V (le_refl |ω|)) p.turn.2.2.2 μ p.landed _ _
    (one_div_nonneg.mpr p.positive.le) p.meter y hy

theorem sample.floor (hc : gains B C) (hC : 0 < C) (hD : 0 < D) (hd : reserves B D)
    (hy : y ∈ O.extent) :
    let r := C*O.scattering V
    credit O.H.R*(r*O.fieldMass c (O.plate j y) r) ≤
      O.benchMean j c y-heat μ g y+expense B D/β := by
  intro r
  have hn := (slope_range p.mem hy).1
  have hr := O.H.span
  have hh : 0 ≤ O.slopeFactor j y := le_trans (by positivity) hn
  have ha := mul_le_mul hn (p.hinge_floor hc y)
    (mul_nonneg (div_nonneg (mul_pos hC p.scale).le (by norm_num)) (O.mass_pos _ _ _)) hh
  unfold credit r
  linear_combination ha + (abs_le.mp (p.comparison hy)).1 + p.charge hD hd hy

theorem sample.ceiling (hD : 0 < D) (hd : reserves B D) (hy : y ∈ O.extent) :
    let d := magnify B*O.scattering V
    O.benchMean j c y-heat μ g y ≤
      1/O.H.R^2*(d*envelope c O.k (O.plate j y) d)+expense B D/β := by
  intro d
  have hh := slope_range p.mem hy
  have hr := O.H.span
  have hp : 0 < d := mul_pos (zero_lt_one.trans_le (enlarge B)) p.scale
  have hn : 0 ≤ O.slopeFactor j y := le_trans (by positivity) hh.1
  have hu : 2*O.slopeFactor j y ≤ 1/O.H.R^2 := by
    refine (mul_le_mul_of_nonneg_left hh.2 (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    field_simp
    norm_num
  have he := mul_le_mul_of_nonneg_right hu
    (mul_nonneg hp.le (envelope_range c O.k (O.plate j y) d).1)
  have ha := mul_le_mul_of_nonneg_left (p.hinge_ceiling y) hn
  unfold d at *
  linarith only [ha,he,(abs_le.mp (p.comparison hy)).2,p.charge hD hd hy]

end Fusion.Geometry.Optic
