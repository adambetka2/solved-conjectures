module

public import Fusion.Geometry.PairedSignals

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open Optic Strip CellTest MeasureTheory

namespace Optic

open Strip

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}
variable {d q l D a α K β₀ w₀ : ℝ}
variable {Y y₀ y₁ τ C : ℝ} {μ : Landing c} {g H H' : ℝ → ℝ}
variable {B : FlightBox} {E M V : ℝ}
variable {L U κ m R : ℝ}
theorem tuning.experiment
    (p : tuning B α (lowerGain B.R C) (upperGain B) (expense B D) κ m K β₀ w₀)
    (e : O.eligible B.R α K β₀ w₀ β γ r) (hB : O.box B.Ω B.drive = B)
    (hc : gains B C) (hC : 0 < C) (hD : 0 < D) (hd : reserves B D) :
    O.pairLaw B.Ω r β γ (lowerGain B.R C/2)
      (pairBound B α (lowerGain B.R C) (upperGain B) (expense B D)) := by
  have hr := e.pose
  rw [← e.span] at hr
  have hh := record_range hr (p.base e) (p.order e) B.Ω
  refine ⟨hh,?_⟩
  rintro j hj _ _ ⟨⟨ω,g,hw,hg⟩,ω',g',hw',hg'⟩
  obtain ⟨c,h⟩ := assembled (hh.1 hj)
  obtain ⟨F,μ,a,rfl⟩ := p.sample_of_trace e hB hj h le_rfl hw hg
  obtain ⟨F',μ',a',rfl⟩ := p.sample_of_trace e hB hj h (p.order e) hw' hg'
  have ha := a.result hc hC hD hd
  have hb := a'.result hc hC hD hd
  exact ⟨ha.top,hb.top,fun _ _ => p.maxima e ha hb hB (hh.1 hj),
    fun _ => p.spot e ha hb hB (hh.1 hj)⟩

end Optic

theorem thermal_pair : ThermalPairTarget := by
  refine ⟨Optic.realize,?_⟩
  intro R Ω α hr hΩ ha
  let B := Optic.bounds R Ω hr hΩ
  obtain ⟨C,hC,hc⟩ := positive_gain B
  obtain ⟨D,hD,hd⟩ := reserves_exist B
  obtain ⟨κ,m,K,β₀,w₀,p⟩ := tune B ha.1 (lower_gain_pos B.span hC) (upper_gain_pos B)
    (expense_pos B hD)
  refine ⟨_,_,K,β₀,w₀,half_pos p.lower,p.ceiling_pos,p.ratio,p.one,p.limit,?_⟩
  intro O β γ r e
  exact p.experiment e (box_eq hr hΩ e.span) hc hC hD hd

end Fusion.Geometry
