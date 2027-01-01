module

public import Fusion.Transport.RapidPower
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Geometry

variable {S : Cell}

abbrev Marks (S : Cell) :=
  (Side S.Q × Side S.Q) × (Side S.R × Side S.R)

def Marks.exponential (f : Marks S) : Marks S :=
  ((⟨fun y => exp (f.1.1 y), f.1.1.continuous.rexp⟩,
    ⟨fun y => exp (f.1.2 y), f.1.2.continuous.rexp⟩),
   (⟨fun x => exp (f.2.1 x), f.2.1.continuous.rexp⟩,
    ⟨fun x => exp (f.2.2 x), f.2.2.continuous.rexp⟩))

def Island.priced (k θ : ℝ) (v w : Flow S) (ψ : Rect S → ℝ) : Prop :=
  ∀ z, ∃ α : ℝ,
    let h := heightSq k z.1 z.2
    let r := strength k θ z.1 z.2
    let p := (v z).1-(w z).1-α*z.1.val
    let q := (v z).2-(w z).2+α*z.2.val
    α^2/(4*h*r)+(p-q)^2/(8*S.a^2)+(p+q)^2/(8*S.a^2*h) ≤ ψ z

namespace Flux

def distance (F G : Flux S) : ℝ :=
  MeasureTheory.tvDist (F.plus : Measure (Segment S.Q)) G.plus +
  MeasureTheory.tvDist (F.minus : Measure (Segment S.Q)) G.minus +
  MeasureTheory.tvDist (F.high : Measure (Segment S.R)) G.high +
  MeasureTheory.tvDist (F.low : Measure (Segment S.R)) G.low

def read (F : Flux S) (f g : Segment S.Q → ℝ) (h j : Segment S.R → ℝ) : ℝ :=
  (∫ y, f y ∂(F.plus : Measure (Segment S.Q))) +
  (∫ y, g y ∂(F.minus : Measure (Segment S.Q))) +
  (∫ x, h x ∂(F.high : Measure (Segment S.R))) +
  ∫ x, j x ∂(F.low : Measure (Segment S.R))

def score (F : Flux S) (f : Marks S) : ℝ :=
  F.read f.1.1 f.1.2 f.2.1 f.2.2

def aligned (F G : Flux S) : Prop :=
  ∀ (M : ℝ) (f g : Segment S.Q → ℝ) (h j : Segment S.R → ℝ), 0 ≤ M →
    Measurable f → Measurable g → Measurable h → Measurable j →
    (∀ y, |f y| ≤ M) → (∀ y, |g y| ≤ M) → (∀ x, |h x| ≤ M) → (∀ x, |j x| ≤ M) →
    |F.read f g h j-G.read f g h j| ≤ M*F.distance G

end Flux

def VariationTarget : Prop :=
  ∀ (S : Cell) (k θ ν : ℝ) (v w : Flow S) (F : Flux S) (ψ : Rect S → ℝ),
    Island.admissible S k θ → Continuous w → limited w ν → F.movingSteady k θ v →
    Integrable ψ (F.heat : Measure (Rect S)) → priced k θ v w ψ →
    let C := ∫ z, ψ z ∂(F.heat : Measure (Rect S))
    ∃ G : Flux S, G.movingSteady k θ w ∧ F.distance G ^ 2 ≤ 2*C ∧ F.aligned G ∧
      ∀ f : Marks S, exp (F.score f-C) ≤ G.score f.exponential

def SwirlDistanceTarget : Prop :=
  ∀ (S : Cell) (k θ e β β' ω ω' : ℝ) (F : Flux S), Island.admissible S k θ →
    |e| = 1 → 0 ≤ β → 0 ≤ β' → F.movingSteady k θ (swirl S k θ e β ω) →
    ∃ G : Flux S, G.movingSteady k θ (swirl S k θ e β' ω') ∧ F.aligned G ∧
      2*F.distance G ^ 2 ≤ (β-β')^2*load F.heat+((ω-ω')^2/S.a^2)*F.weighted

def DetectorTarget : Prop :=
  ∀ (S : Cell) (k θ Θ K e β ω₀ : ℝ), Island.admissible S k θ → θ ≤ Θ → S.a ≤ K →
    |e| = 1 → rapidFloor S.R S.Q Θ K ≤ β →
    (∃ F : Flux S, F.movingSteady k θ (swirl S k θ e β ω₀)) ∧
    ∀ F : Flux S, F.movingSteady k θ (swirl S k θ e β ω₀) →
    ∀ ω ε : ℝ, 0 ≤ ε → S.diameterSq*(ω-ω₀)^2 ≤ β*gainFloor S.R S.Q Θ*S.a^2*ε^2 →
    ∃ G : Flux S, G.movingSteady k θ (swirl S k θ e β ω) ∧ F.aligned G ∧ F.distance G ≤ ε

end Fusion.Transport
