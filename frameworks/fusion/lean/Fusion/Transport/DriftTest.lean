module

public import Fusion.Transport.Drift

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island Geometry

variable {S : Cell}

def Flux.contrast (F G : Flux S) : ℝ := (F.labelMoment - G.labelMoment)/2

def Flux.reading (F G : Flux S) (d ξ : ℝ) : Prop :=
  0 ≤ ξ ∧ |d-F.contrast G| ≤ ξ

def Cell.insetMean (S : Cell) (k : ℝ) : ℝ :=
  bentInput S k (fun x y => (S.R^4-x^4)*(S.Q^4-y^4))

def Cell.minimumGain (S : Cell) (k θ : ℝ) : ℝ :=
  √(1-curvature k S.R S.Q)/S.factor θ

def Cell.driftCharge (S : Cell) : ℝ := 4*S.R^2*S.Q^2*max (S.R^2) (S.Q^2)

def Cell.reversalRange (S : Cell) (k θ : ℝ) : Prop :=
  S.Q = S.R ∧ k*S.R ≤ 1/10 ∧ θ*S.R^2 ≤ 1/40 ∧ S.a ≤ S.R/100 ∧
  ∀ x, |x-S.d| ≤ S.w+S.b →
    |bentX k x (S.sourceY x)| ≤ 9*S.R/16 ∧ |bentY k x (S.sourceY x)| ≤ 9*S.R/16

def DriftInverseTarget : Prop :=
  ∀ (S : Cell) (k θ : ℝ) (v w : Flow S) (F G : Flux S) (d ξ : ℝ),
    Island.admissible S k θ → F.movingSteady k θ v → G.movingSteady k θ w → F.reading G d ξ →
    let α := k^2*S.a^2
    let J := S.insetMean k
    let l := S.minimumGain k θ
    let K := S.driftCharge
    let z := max 0 (d+ξ)
    (∀ ν, limited v ν → limited w ν →
      (3/S.factor θ^2-3*ν)*max 0 (|d|-ξ) ≤ (ν+2*α)*S.boost k 0) ∧
    ∀ ω η, 0 ≤ ω → limited (v-crossed S k θ ω) η → limited (w-crossed S k θ (-ω)) η →
      K*z < l*J →
        ω ≤ max ((η+4*α)/l) (((η+2*α)*J+capacity S η*z)/(l*J-K*z))

def DriftDecisionTarget : Prop :=
  ∀ (S : Cell) (k θ : ℝ) (v w : Flow S) (F G : Flux S) (d : ℝ),
    Island.admissible S k θ → S.reversalRange k θ →
    F.movingSteady k θ v → G.movingSteady k θ w → F.reading G d (3*S.R^2/2000) →
    (limited v (1/4000) → limited w (1/4000) → d < 7*S.R^2/4000) ∧
    ∀ ω η, 1/10 ≤ ω → η ≤ ω/5 → limited (v-crossed S k θ ω) η →
      limited (w-crossed S k θ (-ω)) η → 7*S.R^2/4000 < d

end Fusion.Transport
