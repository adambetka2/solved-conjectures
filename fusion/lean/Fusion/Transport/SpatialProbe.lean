module

public import Fusion.Geometry.LabelReading
public import Fusion.Transport.Voltage

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry

variable {S : Cell}

namespace Island

def spatial (A b x : ℝ) : ℝ := exp (-(A*|b|))*probe b x

def transfer (k : ℝ) (z : Rect S) : ℝ := S.a^2*Geometry.normSq k z.1 z.2

def tilt (b : ℝ) (z : Rect S) : ℝ := exp (-b*(z.1.val*z.2.val))

def sector (k : ℝ) (v : Flow S) (L U : ℝ) : Prop :=
  L ≤ U ∧ ∀ z, L*transfer k z ≤ current k v z ∧ current k v z ≤ U*transfer k z

def dispersion (A h : ℝ) : ℝ := (exp (A*h)-1)/(exp (A*h)+1)

def sectorCost (A L U : ℝ) : ℝ := 2*(1+A*max |L| |U|)

def guideError (k θ : ℝ) (v : Flow S) (ω η : ℝ) : Prop :=
  0 ≤ η ∧ ∀ z, |across v z-ω*strength k θ z.1 z.2*Geometry.normSq k z.1 z.2| ≤
    η*(z.1.val^2+z.2.val^2)

def lowerDrive (S : Cell) (k θ ω η : ℝ) : ℝ :=
  min (ω/S.factor θ) ω/S.a^2 - (η+4*k^2*S.a^2)/(S.a^2*(1-curvature k S.R S.Q))

def upperDrive (S : Cell) (k θ ω η : ℝ) : ℝ :=
  max (ω/S.factor θ) ω/S.a^2 + η/(S.a^2*(1-curvature k S.R S.Q))

end Island

def Cell.quarticGap (S : Cell) (k : ℝ) : ℝ :=
  bentInput S k fun x y => (S.R^4-x^4)*(S.Q^4-y^4)

def Flux.tiltMass (F : Flux S) (k b : ℝ) : ℝ :=
  ∫ z, tilt b z*transfer k z ∂(F.heat : Measure (Rect S))

def Flux.spatialRate (F : Flux S) (k : ℝ) (v : Flow S) (b : ℝ) : ℝ :=
  (∫ z, tilt b z*current k v z ∂(F.heat : Measure (Rect S)))/F.tiltMass k b

def Flux.deltaProbe (F : Flux S) (k b : ℝ) : ℝ :=
  F.output (fun z => spatial (S.R*S.Q) b (z.1*z.2)) -
    bentInput S k (fun x y => spatial (S.R*S.Q) b (x*y))

def SpatialTarget : Prop :=
  (∀ A b : ℝ, 0 < A → Monotone (spatial A b) ∧ ProbeClass A (spatial A b)) ∧
  ∀ (S : Cell) (F : Flux S) (k θ : ℝ) (v : Flow S) (L U : ℝ),
    Island.admissible S k θ → F.movingSteady k θ v → sector k v L U →
      let A := S.R*S.Q
      let Z := F.tiltMass k
      let Ψ := F.deltaProbe k
      let P := F.spatialRate k v
      ((0 < S.quarticGap k ∨ F.spread k ≠ 0) → 0 < F.weighted) ∧
      |F.spread k| ≤ sectorCost A L U * Z 0 ∧
      S.a^2*(1-curvature k S.R S.Q)*F.weighted ≤ Z 0 ∧ Z 0 ≤ S.a^2*F.weighted ∧
      (∀ b, exp (-(A*|b|))*Z 0 ≤ Z b ∧ Z b ≤ exp (A*|b|)*Z 0) ∧
      (0 < F.weighted →
        (∀ b, 0 < Z b ∧ L ≤ P b ∧ P b ≤ U ∧ Ψ b = exp (-(A*|b|))*Z b*(P b-b)) ∧
        Continuous Ψ ∧ (∃ r, Ψ r = 0) ∧ (∀ r, Ψ r = 0 → L ≤ r ∧ r ≤ U) ∧
        (Ψ 0 = 0 ↔ F.labelMoment = S.labelInput k))

def InverseProbeTarget : Prop :=
  ∀ (S : Cell) (F : Flux S) (k θ : ℝ) (v : Flow S) (L U : ℝ),
    Island.admissible S k θ → F.movingSteady k θ v → sector k v L U → 0 < F.weighted →
      let A := S.R*S.Q
      let w := U-L
      let Z := F.tiltMass k
      let Ψ := F.deltaProbe k
      let P := F.spatialRate k v
      (∀ b c, |P b-P c| ≤ w*dispersion A |b-c|) ∧
      (A*w ≤ 2 →
        (∃! r, Ψ r = 0) ∧ ∀ r, Ψ r = 0 →
          (∀ b, b ≠ r →
            let h := |b-r|
            0 < h-w*dispersion A h ∧ (b < r → 0 < Ψ b) ∧ (r < b → Ψ b < 0) ∧
            exp (-(2*A*|b|))*Z 0*(h-w*dispersion A h) ≤ |Ψ b| ∧
            |Ψ b| ≤ Z 0*(h+w*dispersion A h)) ∧
          ∀ b m ξ, 0 ≤ ξ → |m-Ψ b| ≤ ξ →
            (1-A*w/2)*|r-b| * |F.spread k| ≤ sectorCost A L U * exp (2*A*|b|)*(|m|+ξ))

def GuideProbeTarget : Prop :=
  ∀ (S : Cell) (F : Flux S) (k θ : ℝ) (v : Flow S) (ω η : ℝ),
    Island.admissible S k θ → F.movingSteady k θ v → guideError k θ v ω η →
      let L := lowerDrive S k θ ω η
      let U := upperDrive S k θ ω η
      sector k v L U ∧ ∀ b m ξ, 0 ≤ ξ → |m-F.deltaProbe k b| ≤ ξ →
        (ξ < m → b < U) ∧ (m < -ξ → L < b)

end Fusion.Transport
