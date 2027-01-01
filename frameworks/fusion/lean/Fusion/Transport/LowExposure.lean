module

public import Fusion.Transport.PlateLoss

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry Set Classical

variable {S : Cell}

def Flux.lowHeat (F : Flux S) (l : ℝ) : ℝ :=
  ∫ z : Rect S, (if z.1.val*z.2.val ≤ l^2/2 then z.1.val^2+z.2.val^2 else 0)
    ∂(F.heat : Measure (Rect S))

def LowExposureTarget : Prop :=
  ∀ R Q Θ Ω K l : ℝ, 0 < R → 0 < Q → 0 ≤ Θ → 0 ≤ Ω → 0 < K → 0 < l →
    ∃ C : ℝ, 0 < C ∧
    ∀ (S : Cell) (F : Flux S) (k θ e β ω : ℝ),
      S.R = R → S.Q = Q → S.a ≤ K → Island.admissible S k θ → θ ≤ Θ → S.insidePad k l →
      F.turns k θ e β ω Ω → β^2*F.lowHeat l ≤ C

def Flux.tiltHeat (F : Flux S) (b t : ℝ) : ℝ :=
  ∫ z : Rect S, (z.1.val^2+z.2.val^2)*exp (b*(z.1.val*z.2.val)-t)
    ∂(F.heat : Measure (Rect S))

def Flux.pastHeat (F : Flux S) (σ v : ℝ) : ℝ :=
  ∫ z : Rect S, (if v ≤ σ*(z.1.val*z.2.val) then z.1.val^2+z.2.val^2 else 0)
    ∂(F.heat : Measure (Rect S))

def Island.rateCost (R Q Ω K : ℝ) : ℝ := Ω+K^2/(R^2+Q^2)

def Island.gapSlope (R Q δ : ℝ) : ℝ := δ/(4*(R^2+Q^2))

def Island.gapRate (R Q Θ K δ : ℝ) : ℝ :=
  let η := gapSlope R Q δ
  gainFloor R Q Θ*η/(2*(4*diffusionCap R Q K*η^2+K^2))

def TiltedExitTarget : Prop :=
  ∀ R Q Θ Ω K : ℝ, 0 < R → 0 < Q → 0 ≤ Θ → 0 ≤ Ω → 0 < K →
    ∀ (S : Cell) (F : Flux S) (k θ e β ω : ℝ),
      S.R = R → S.Q = Q → S.a ≤ K → Island.admissible S k θ → θ ≤ Θ → F.turns k θ e β ω Ω →
      ∀ p b t : ℝ, 0 < p →
        let c := gainFloor R Q Θ
        let z := fun x => b*x-t
        (14+K^2/(R^2+Q^2))*p+4*diffusionCap R Q K*p^2+rateCost R Q Ω K* |b| +K^2*b^2 ≤ p*β*c →
        F.output (fun w => exp (z (w.1*w.2)))+p*β*c*F.tiltHeat b t ≤
          exp (2*p*(R^2+Q^2))*bentInput S k (fun x y => exp (z (x*y))) ∧
        F.onLabels {u | 0 ≤ z u} ≤
          bentInput S k (fun x y => min 1 (3*exp (z (x*y)+2*p*(R^2+Q^2))))

def GapExitTarget : Prop :=
  ∀ R Q Θ Ω K : ℝ, 0 < R → 0 < Q → 0 ≤ Θ → 0 ≤ Ω → 0 < K →
    ∀ (S : Cell) (F : Flux S) (k θ e β ω : ℝ),
      S.R = R → S.Q = Q → S.a ≤ K → Island.admissible S k θ → θ ≤ Θ → F.turns k θ e β ω Ω →
      ∀ σ v δ : ℝ, |σ| = 1 → 0 < δ →
        (∀ x, |x-S.d| ≤ S.w+S.b → σ*sampleLabel S k x ≤ v-δ) →
        let c := gainFloor R Q Θ
        let η := gapSlope R Q δ
        let D := gapRate R Q Θ K δ
        2*((14+K^2/(R^2+Q^2))+rateCost R Q Ω K/η) ≤ β*c →
        F.onLabels {u | v ≤ σ*u}+η*D*c*β^2*F.pastHeat σ v ≤ exp (-β*D*δ/2)

end Fusion.Transport
