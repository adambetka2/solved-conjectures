module

public import Gromov.LocalDecomp.TorusThreeSeven
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace CliffordTorus

open Gromov.LocalDecomp
open scoped Matrix.Norms.Elementwise

abbrev Angles := Fin 3 → ℝ
abbrev Domain := Fin 3 → ℂ
abbrev Ambient := Fin 7 → ℂ
abbrev Tensor := Matrix (Fin 3) (Fin 3) ℂ

def strip (r : ℝ) : Set Domain := {z | ∀ i, |(z i).im| < r}

def realPoint (x : Angles) : Domain := fun i => x i

def angles (x : Angles) : Torus 3 := ⟨fun i => Circle.exp (x i)⟩

def standard (z : Domain) : Ambient :=
  ![Complex.cos (z 0), Complex.sin (z 0), Complex.cos (z 1), Complex.sin (z 1),
    Complex.cos (z 2), Complex.sin (z 2), 0]

def periodic {E : Type} (r : ℝ) (f : Domain → E) : Prop :=
  ∀ z ∈ strip r, ∀ k : Fin 3 → ℤ,
    f (fun i => z i + 2 * (Real.pi : ℂ) * k i) = f z

def realMetric (g : Domain → Tensor) (x : Angles) : Matrix (Fin 3) (Fin 3) ℝ :=
  (g (realPoint x)).map Complex.re

def metricData (R : ℝ) (g : Domain → Tensor) : Prop :=
  DifferentiableOn ℂ g (strip R) ∧ periodic R g ∧
  (∀ z ∈ strip R, (g z).IsSymm) ∧
  (∀ x i j, (g (realPoint x) i j).im = 0) ∧ ∀ x, (realMetric g x).PosDef

def pullback (Y : Domain → Ambient) (z : Domain) : Tensor :=
  Matrix.of fun i j => ∑ a, fderiv ℂ Y z (Pi.single i 1) a * fderiv ℂ Y z (Pi.single j 1) a

def realizes (r : ℝ) (g : Domain → Tensor) (Y : Domain → Ambient) : Prop :=
  DifferentiableOn ℂ Y (strip r) ∧ periodic r Y ∧
  (∃ f : Torus 3 → (Fin 7 → ℝ), Topology.IsEmbedding f ∧
    ∀ x a, Y (realPoint x) a = (f (angles x) a : ℂ)) ∧
  (∀ x, Function.Injective (fderiv ℝ (Y ∘ realPoint) x)) ∧
  ∀ z ∈ strip r, pullback Y z = g z

def nearOn {E : Type} [NormedAddCommGroup E] (r ε : ℝ) (f g : Domain → E) : Prop :=
  ∃ b : ℝ, b < ε ∧ ∀ z ∈ strip r, ‖f z - g z‖ ≤ b

def StripPerturbation : Prop :=
  ∀ R r ε : ℝ, 0 < r → r < R → 0 < ε →
    ∃ η : ℝ, 0 < η ∧ ∀ g : Domain → Tensor, metricData R g →
      nearOn R η g (fun _ => 1) →
      ∃ Y : Domain → Ambient, realizes r g Y ∧ nearOn r ε Y standard

def smoothNear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (ε : ℝ) (f g : Domain → E) : Prop :=
  ∀ j ≤ k, ∀ x : Angles,
    ‖iteratedFDeriv ℝ j (f ∘ realPoint - g ∘ realPoint) x‖ < ε

def AnalyticPerturbation : Prop :=
  ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ (m : ℕ) (η : ℝ), 0 < η ∧
    ∀ (R : ℝ) (g : Domain → Tensor), 0 < R → metricData R g →
      smoothNear m η g (fun _ => 1) →
      ∃ (r : ℝ) (Y : Domain → Ambient), 0 < r ∧ r ≤ R ∧
        realizes r g Y ∧ smoothNear k ε Y standard

def RegularCone : Prop :=
  RegularFlatTorusImmersion 3 7 TorusThreeSeven.coneTorus37 ∧
  TorusPerturbationProperty 3 7 TorusThreeSeven.coneTorus37

end CliffordTorus
end
