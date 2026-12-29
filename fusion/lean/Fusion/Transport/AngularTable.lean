module

public import Fusion.Transport.Angular
public import Fusion.Geometry.ScanRisk

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Geometry Probe Probe.Experiment

namespace Angular

variable {S : Cell}

abbrev Report := ℝ → ℝ → ℝ → ℝ → ℝ

def record (T : Table S) : Report := fun e j p t => (T e j).wave p t

def bandwidth (E : Experiment) (S : Cell) : Prop :=
  0 < E.h ∧ S.a ≤ E.h*√E.β ∧ 2*E.Ω ≤ E.h*E.β*√E.β

def accepts (E : Experiment) (S : Cell) (k θ ω : ℝ) (A : Report) : Prop :=
  ∀ e j p t, |e| = 1 → |j| ≤ E.Ω → |p| * E.h ≤ 1 →
    ∃ (v : Flow S) (F : Flux S), (E.field e (ω+j)).fits k θ v ∧ F.movingSteady k θ v ∧
      |A e j p t-F.wave p t| ≤ E.ε+|p| *E.ρ

def allowed (E : Experiment) (S : Cell) (k θ I : ℝ) : Set ℝ :=
  {d | 0 ≤ d ∧ ∃ action : Report → ℝ, (∀ A, |action A| ≤ I) ∧
    ∀ A ω, |ω| ≤ E.Ω → accepts E S k θ ω A → |ω+action A| ≤ d}

def risk (E : Experiment) (S : Cell) (k θ I : ℝ) := sInf (allowed E S k θ I)

def hidden (E : Experiment) (S : Cell) (k θ ω : ℝ) (A : Report) : Prop :=
  ∃ u, |u| ≤ E.Ω ∧ |u-ω| ≤ E.ζ ∧ ∀ e j, |e| = 1 → |j| ≤ E.Ω →
    let v := swirl S k θ e E.β (u+j)
    (E.field e (ω+j)).fits k θ v ∧
      ∀ F : Flux S, F.movingSteady k θ v →
        ∀ p t, |p| * E.h ≤ 1 → |A e j p t-F.wave p t| ≤ E.ε+|p| *E.ρ

def length (E : Experiment) := max E.h (E.ρ/E.ε)

def foldScale (w l ε : ℝ) := max (ε*l) (max (ε*w*√l) (ε^2*w^2))

def straightScale (w l ε : ℝ) := ε*max l w

def obstruction (E : Experiment) (S : Cell) (k θ R : ℝ) : Prop :=
  (∀ T : Table S, E.reference k θ 0 T → ∀ ω, |ω| ≤ min E.Ω R →
    accepts E S k θ ω (record T) ∧ hidden E S k θ ω (record T)) ∧
  ∀ I : ℝ, 0 ≤ I →
    Imaging.cap E I R ≤ risk E S k θ I ∧ risk E S k θ I ≤ E.Ω ∧
    (E.Ω ≤ R → risk E S k θ I = E.Ω)

end Angular

open Angular

def AngularTableTarget : Prop :=
  ∀ (B : FlightBox) (m₀ s₀ : ℝ), 0 < m₀ → 0 < s₀ →
    ∃ c C β₀ : ℝ, 0 < c ∧ 1 ≤ C ∧ 1 ≤ β₀ ∧
    ∀ (E : Experiment) (S : Cell) (k θ : ℝ),
      E.valid B → bandwidth E S → B.contains S k θ → m₀ ≤ S.m → S.m ≤ 1 → 0 < S.w →
      β₀ ≤ E.β → C ≤ E.β*E.ε →
      (∀ u, |u| ≤ E.Ω → ∃ T : Table S, E.reference k θ u T) ∧
      obstruction E S k θ (E.ζ+c*E.β*foldScale S.w (length E) E.ε) ∧
      (separated S k s₀ →
        obstruction E S k θ (E.ζ+c*E.β*straightScale S.w (length E) E.ε))

end Fusion.Transport
