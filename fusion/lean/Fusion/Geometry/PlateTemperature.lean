module

public import Fusion.Geometry.PeakCooling
public import Fusion.Geometry.MountedRange

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

open CellTest MeasureTheory

namespace Optic

variable (O : Optic)

def extent := Icc (-3*O.H.R) (3*O.H.R)

def linear (y : ℝ) := Strip.part (3*O.H.R) (Geometry.trim (3*O.H.R) y)

def graded (ε : ℝ) (g : ℝ → ℝ) :=
  Strip.grade g ∧ g (-3*O.H.R) = 0 ∧ g (3*O.H.R) = 1 ∧
  ∀ y ∈ O.extent, |g y-O.linear y| ≤ ε

def plate (j y : ℝ) := (O.field j).X (3*O.H.R) y*(O.field j).Y (3*O.H.R) y

def foot (j x : ℝ) : ℝ := by
  classical
  exact if h : ∃ y ∈ O.extent, O.plate j y = Geometry.trim (O.H.R^2) x then
    Classical.choose h else 0

def reading (j x : ℝ) := O.linear (O.foot j x)

def slopeFactor (j y : ℝ) := 1/(6*O.H.R*deriv (O.plate j) y)

def benchMean (j : ℝ) (c : Cell) (y : ℝ) :=
  bentInput c O.k (fun u v => Strip.green (O.linear y) (O.reading j (u*v)))

def heat {c : Cell} (μ : Landing c) (g : ℝ → ℝ) (y : ℝ) :=
  Strip.temperature μ g (g y)

def physicalError {c : Cell} (F : Flux c) (ζ ε : ℝ) :=
  (2*ε+15*O.Δ/(6*O.H.R))*load F.plus+(1-load F.plus)/4+
    (5/O.H.R^2)*F.hingeCost O.k ζ+(2/O.H.R^4)*c.a^2*F.weighted

def physicalLaw (j : ℝ) :=
  (∀ y ∈ O.extent, deriv (O.plate j) y ∈ Icc O.H.R (6*O.H.R)) ∧
  (∀ x, |x| ≤ O.H.R^2 →
    O.foot j x ∈ Icc (-2*O.H.R) (2*O.H.R) ∧ O.plate j (O.foot j x) = x ∧
      ∀ y ∈ O.extent, O.plate j y = x → y = O.foot j x) ∧
  ∀ c, O.matched j c → ∀ (ζ : ℝ) (v : Flow c) (F : Flux c),
    Island.transverse v ζ → F.movingSteady O.k (O.drive j).θ v →
      ∀ μ, O.device.lands 8 (O.field j) 1 F μ → ∀ ε g, 0 ≤ ε → O.graded ε g →
        ∀ y ∈ O.extent,
          |O.benchMean j c y-heat μ g y-O.slopeFactor j y*F.hingeShift O.k (O.plate j y)| ≤
            O.physicalError F ζ ε

end Optic

def PlateTemperatureTarget : Prop :=
  ∀ O : Optic, O.graded 0 O.linear ∧ ∀ j ∈ Icc O.lo O.hi, O.physicalLaw j

end Fusion.Geometry
