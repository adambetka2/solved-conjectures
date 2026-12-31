module

public import Fusion.Geometry.MeanSeparation
public import Fusion.Geometry.MeanVacancy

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

def reserves (B : FlightBox) (D : ℝ) :=
  ∀ (c : Cell) (F : Flux c) (k θ V ω : ℝ), B.contains c k θ → F.turns k θ 1 V ω B.Ω →
    V*F.weighted ≤ D ∧ V*(1-load F.plus) ≤ D

theorem reserves_exist (B : FlightBox) : ∃ D : ℝ, 0 < D ∧ reserves B D := by
  obtain ⟨D,hD,he⟩ := dominant_face B.R B.Q B.Θ B.Ω B.K B.l
    B.span B.depth B.guide B.drive B.layer B.pad
  refine ⟨D,hD,?_⟩
  rintro c F k θ V ω ⟨hr,hq,hk,ha,ht,hl⟩ hf
  simpa [Flux.leader] using he c F k θ 1 V ω hr hq hk ha ht hl hf

structure sample (O : Optic) (B : FlightBox) (j β V ω : ℝ) (c : Cell) (F : Flux c)
    (μ : Landing c) (g : ℝ → ℝ) : Prop extends O.centered j c where
  inlet : Strip.launch B (1/4) c O.k (O.drive j).θ
  turn : F.turns O.k (O.drive j).θ 1 V ω B.Ω
  interval : onset B ≤ β
  above : β ≤ V
  contact : β*O.Δ ≤ O.H.R
  landed : O.device.lands 8 (O.field j) 1 F μ
  meter : O.graded (1/β) g
  diffuse : |ω|/V ≤ c.a/√V

variable (p : O.sample B j β V ω c F μ g)

include p

theorem sample.span : O.H.R = B.R := (geometry p.matchCell).1.symm.trans p.inlet.1.1

theorem sample.depth : O.H.R = B.Q := (geometry p.matchCell).2.1.symm.trans p.inlet.1.2.1

theorem sample.speed : 1 ≤ β := (onset_one B).trans p.interval

theorem sample.positive : 0 < β := zero_lt_one.trans_le p.speed

theorem sample.fast : 0 < V := p.positive.trans_le p.above

theorem sample.thick : c.a = O.thickness := (geometry p.matchCell).2.2.1

theorem sample.scale : 0 < O.scattering V := by
  rw [scattering,← p.thick]
  exact div_pos c.layer (sqrt_pos.mpr p.fast)

theorem sample.radius : resolution B c V ω = magnify B*O.scattering V := by
  rw [resolution,max_eq_left p.diffuse,p.thick,scattering]

theorem sample.top : ∃ y, O.highest (heat μ g) y := by
  have ha : heating B (1/4) (O.rig j c) V ω 1 F μ g := by
    refine ⟨p.inlet,by norm_num,p.interval.trans p.above,p.turn,p.landed,p.meter.1,?_⟩
    filter_upwards with z
    have hu := p.meter.1.2.2 z.2
    have hv := part_range c.depth (abs_le.mpr z.1.property)
    change |g z.2-part c.Q z.1.val| ≤ V*1/V
    rw [mul_one,div_self p.fast.ne',abs_le]
    constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]
  obtain ⟨t,ht,he⟩ := ha.top
  obtain ⟨y,hy,rfl⟩ := p.meter.onto ht
  exact ⟨y,hy,fun x _ => he (p.meter.1.2.2 x)⟩

end Fusion.Geometry.Optic
