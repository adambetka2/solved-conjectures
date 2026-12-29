module

public import Fusion.Transport.RoughWave
public import Fusion.Transport.Variation
public import Fusion.Geometry.PhaseInverse

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Geometry

namespace Probe

structure Experiment where
  β : ℝ
  Ω : ℝ
  t : ℝ
  h : ℝ
  ε : ℝ
  ρ : ℝ
  ν : ℝ
  ζ : ℝ

def feed (S : Cell) (k t h : ℝ) : Prop :=
  ∀ x, |x-S.d| ≤ S.w+S.b → |sampleLabel S k x-t| ≤ h

namespace Experiment

variable (E : Experiment)

def valid (B : FlightBox) : Prop :=
  1 ≤ E.β ∧ 0 ≤ E.Ω ∧ 2*E.Ω ≤ B.Ω ∧ 0 ≤ E.h ∧ 0 ≤ E.ε ∧ 0 ≤ E.ρ ∧ 0 ≤ E.ν ∧ 0 ≤ E.ζ

def field (e u : ℝ) : Flight.DriveRange := ⟨e,E.β,u,E.ν,E.ζ⟩

def possible (S : Cell) (k θ ω j p y : ℝ) : Prop :=
  ∃ (v : Flow S) (F : Flux S), (E.field 1 (ω+j)).fits k θ v ∧ F.movingSteady k θ v ∧
    |y-F.wave p E.t| ≤ E.ε+|p| *E.ρ

def error := E.ε+(1+E.ν)/E.β

def scale (a : ℝ) := max (a*√E.β) (E.β*E.h)

def floor (a D : ℝ) := D*(E.error*E.scale a+E.β*E.ρ+E.ζ)

def radius (a D : ℝ) (n : ℕ) := min E.Ω ((D*E.error)^n*E.Ω+2*E.floor a D)

def frequency (a δ D : ℝ) (n : ℕ) := δ*E.β/max (E.radius a D n) (E.scale a)

def inverse (S : Cell) (k θ δ D : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  let r := E.radius S.a D n
  let p := E.frequency S.a δ D n
  sSup (insert (-r) {u : ℝ | u ∈ Set.Icc (-r) r ∧ Wave.prediction S k θ E.β u p E.t ≤ y})

def update (S : Cell) (k θ δ D : ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  if E.radius S.a D (n+1) = E.Ω then 0 else
    trim E.Ω (x+E.inverse S k θ δ D n y)

def center (S : Cell) (k θ δ D : ℝ) (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => E.update S k θ δ D n (center S k θ δ D y n) (y n)

def queried (S : Cell) (k θ δ D ω : ℝ) (y : ℕ → ℝ) (n : ℕ) : Prop :=
  E.possible S k θ ω (-E.center S k θ δ D y n) (E.frequency S.a δ D n) (y n)

def guaranteed (S : Cell) (k θ δ D ω : ℝ) (y : ℕ → ℝ) (n : ℕ) : Prop :=
  let x := E.center S k θ δ D y n
  let r := E.radius S.a D n
  |x| ≤ E.Ω ∧ |ω-x| ≤ r ∧ 0 < E.frequency S.a δ D n ∧
    ∀ I : ℝ, 0 ≤ I →
      let j := -trim I x
      |j| ≤ I ∧ |ω+j| ≤ max (E.Ω-I) r

def ambiguity (B : FlightBox) (a : ℝ) :=
  min E.Ω (E.ζ+√(gainFloor B.R B.Q B.Θ/(B.R^2+B.Q^2))*E.ε*a*√E.β)

abbrev Table (S : Cell) := ℝ → ℝ → Flux S

variable {S : Cell}

def reference (k θ ω : ℝ) (T : Table S) : Prop :=
  ∀ e j, |e| = 1 → |j| ≤ E.Ω →
    (T e j).total = 1 ∧ (T e j).movingSteady k θ (swirl S k θ e E.β (ω+j))

def compatible (k θ ω : ℝ) (T : Table S) : Prop :=
  ∃ u, |u-ω| ≤ E.ζ ∧ ∀ e j, |e| = 1 → |j| ≤ E.Ω →
    let v := swirl S k θ e E.β (u+j)
    (E.field e (ω+j)).fits k θ v ∧
    ∃ G : Flux S, G.movingSteady k θ v ∧ (T e j).aligned G ∧ (T e j).distance G ≤ E.ε ∧
      ∀ p t, |(T e j).wave p t-G.wave p t| ≤ E.ε

end Experiment

end Probe

open Probe Probe.Experiment

def AdaptiveTarget : Prop :=
  ∀ B : FlightBox, ∃ δ D : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ D ∧
    ∀ (E : Experiment) (S : Cell) (k θ ω : ℝ), E.valid B → B.contains S k θ →
      D*E.error ≤ 1/2 → feed S k E.t E.h → |ω| ≤ E.Ω →
      (∃ y, ∀ n : ℕ, E.queried S k θ δ D ω y n) ∧
        ∀ (y : ℕ → ℝ) (n : ℕ), (∀ i < n, E.queried S k θ δ D ω y i) →
          E.guaranteed S k θ δ D ω y n

def CommonTableTarget : Prop :=
  ∀ (B : FlightBox) (E : Experiment) (S : Cell) (k θ : ℝ), E.valid B → B.contains S k θ →
    rapidFloor B.R B.Q B.Θ B.K ≤ E.β →
      let τ := E.ambiguity B S.a
      (∀ ω₀, |ω₀| ≤ E.Ω → ∃ T : Table S, E.reference k θ ω₀ T) ∧
      (∀ T : Table S, E.reference k θ 0 T → ∀ ω, |ω| ≤ τ → E.compatible k θ ω T) ∧
      (∀ I : ℝ, 0 ≤ I → ∃ ω₀, |ω₀| ≤ E.Ω ∧ ∀ T : Table S, E.reference k θ ω₀ T →
        ∀ j, |j| ≤ I → ∃ ω, |ω| ≤ E.Ω ∧ E.compatible k θ ω T ∧ max (E.Ω-I) τ ≤ |ω+j|) ∧
      ∀ δ D : ℝ, ∃ y, ∀ ω, |ω| ≤ τ → ∀ n : ℕ, E.queried S k θ δ D ω y n

def CoherentTarget : Prop :=
  (∀ (S : Cell) (k : ℝ), S.m = 1 → S.c = S.d → 0 < k →
    (∀ x, sampleLabel S k x = (sin (2*k*S.d)/(2*k))^2-(x-S.d)^2) ∧
    ∀ h : ℝ, (∃ t, feed S k t h) ↔ (S.w+S.b)^2 ≤ 2*h) ∧
  ∀ (R k Θ Ω K θ β a : ℝ) (n : ℕ), 0 < R → 0 < k → k*R ≤ 1/4 → 0 ≤ Θ → 0 ≤ Ω →
    0 < K → 0 ≤ θ → θ ≤ Θ → 1 ≤ β → 0 < a → a ≤ K → a/√β ≤ R^2/128 →
    ∃ (B : FlightBox) (S : Cell) (t : ℝ), B.R = R ∧ B.Q = R ∧ B.l = R/4 ∧
      B.Θ = Θ ∧ B.Ω = Ω ∧ B.K = K ∧ B.contains S k θ ∧ S.p = n ∧ S.a = a ∧
      S.d = R/2 ∧ S.c = R/2 ∧ S.m = 1 ∧ S.w = √(2*a/√β)/2 ∧ S.b = S.w ∧
      0 < S.w ∧ feed S k t (a/√β)

end Fusion.Transport
