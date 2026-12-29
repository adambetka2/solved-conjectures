module

public import Fusion.Geometry.PlateTemperature

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open CellTest MeasureTheory

namespace Optic

variable (O : Optic)

def thickness := layer O.H.a₀ (1/4)

def scattering (β : ℝ) := O.thickness/√β

def inlet (j x : ℝ) :=
  (sin (O.k*(3*O.H.R/4+3*x/4))/O.k)^2/4-(j+5*x/4)^2/4

def crest (j : ℝ) := sSup (O.inlet j '' Icc (-O.W) O.W)

def band (r : ℝ) := Icc (O.focus-r) (O.focus+r)

def gap (j y : ℝ) := |O.crest j-O.plate j y|

def peakRate (s : ℝ) := s^2/(s+O.w^2)

def spotRate (s d : ℝ) := s^2/(s+O.w*√(s+d))

def traceAt (j v ω ε : ℝ) (g H : ℝ → ℝ) :=
  O.graded ε g ∧ ∃ c, O.matched j c ∧ ∃ F, (O.rig j c).runs 1 v ω F ∧
    ∃ μ, O.device.lands 8 (O.field j) 1 F μ ∧ H = heat μ g

def paired (Ω j β γ : ℝ) (H H' : ℝ → ℝ) :=
  (∃ ω g, |ω| ≤ Ω ∧ O.traceAt j β ω (1/β) g H) ∧
  (∃ ω g, |ω| ≤ Ω ∧ O.traceAt j γ ω (1/β) g H')

def highest (H : ℝ → ℝ) (y : ℝ) := y ∈ O.extent ∧ IsMaxOn H O.extent y

def traces (Ω r β γ : ℝ) :=
  O.band r ⊆ Icc O.lo O.hi ∧ ∀ j ∈ O.band r, ∀ ω, |ω| ≤ Ω →
    (∃ H, O.traceAt j β ω (1/β) O.linear H) ∧ (∃ H, O.traceAt j γ ω (1/β) O.linear H)

def pairLaw (Ω r β γ L U : ℝ) :=
  O.traces Ω r β γ ∧ ∀ j ∈ O.band r, ∀ H H', O.paired Ω j β γ H H' →
    let s := O.scattering β
    (∃ y, O.highest H y) ∧ (∃ y, O.highest H' y) ∧
    (∀ y y', O.highest H y → O.highest H' y' →
      L*O.peakRate s ≤ H' y'-H y ∧ H' y'-H y ≤ U*O.peakRate s) ∧
    ∀ y ∈ O.extent, |H' y-H y| ≤ U*O.spotRate s (O.gap j y) ∧
      (O.crest j-O.plate j y ∈ Icc 0 (O.w^2/64) → L*O.spotRate s (O.gap j y) ≤ H' y-H y)

structure eligible (R α K β₀ w₀ β γ r : ℝ) : Prop where
  span : O.H.R = R
  depth : α ≤ O.thickness
  wet : O.b ≤ O.w
  width : O.w ≤ w₀
  speed : β₀ ≤ β
  ratio : K*β ≤ γ
  contact : β*O.Δ ≤ R
  radius : 0 ≤ r
  pose : 1024*R*r ≤ O.w^2

def realizable : Prop :=
  ∀ (R : ℝ) (p : ℕ) (α b w Δ : ℝ), 0 < R → α ∈ Ioc 0 (R/100) → 0 < b → b ≤ w →
    w ≤ R/256 → Δ ∈ Ioc 0 (R/200000) →
    ∃ O : Optic, O.H.R = R ∧ O.H.p = p ∧ O.thickness = α ∧ O.b = b ∧ O.w = w ∧ O.Δ = Δ

end Optic

def ThermalPairTarget : Prop :=
  Optic.realizable ∧ ∀ R Ω α : ℝ, 0 < R → 0 ≤ Ω → α ∈ Ioc 0 (R/100) →
    ∃ L U K β₀ w₀ : ℝ, 0 < L ∧ 0 < U ∧ 1 < K ∧ 1 ≤ β₀ ∧ w₀ ∈ Ioc 0 (R/256) ∧
      ∀ (O : Optic) β γ r, O.eligible R α K β₀ w₀ β γ r → O.pairLaw Ω r β γ L U

end Fusion.Geometry
