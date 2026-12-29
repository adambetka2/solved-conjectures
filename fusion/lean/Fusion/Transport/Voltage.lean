module

public import Fusion.Transport.DriftTest

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Geometry

variable {S : Cell}

namespace Island

def across (v : Flow S) (z : Rect S) : ℝ := z.2.val*(v z).1+z.1.val*(v z).2

def transverse (v : Flow S) (ζ : ℝ) : Prop :=
  0 ≤ ζ ∧ ∀ z, |across v z| ≤ ζ*(z.1.val^2+z.2.val^2)

def spreadRate (S : Cell) (k ζ : ℝ) : ℝ :=
  S.a^2*(1-curvature k S.R S.Q)-S.R*S.Q*(ζ+4*(k^2*S.a^2))

def spreadCost (S : Cell) (k ζ : ℝ) : ℝ :=
  S.a^2+S.R*S.Q*(ζ+4*(k^2*S.a^2))

end Island

open Island

def Cell.labelSquare (S : Cell) (k : ℝ) : ℝ :=
  bentInput S k (fun x y => (x*y)^2)

def Flux.spread (F : Flux S) (k : ℝ) : ℝ :=
  F.output (fun z => (z.1*z.2)^2) - S.labelSquare k

def Flux.spreadBounds (F : Flux S) (k ζ : ℝ) : Prop :=
  2*spreadRate S k ζ*F.weighted ≤ F.spread k ∧
  |F.spread k| ≤ 2*spreadCost S k ζ*F.weighted ∧
  F.spread k ≤ (S.R*S.Q)^2-S.labelSquare k

def VoltageTarget : Prop :=
  ∀ (S : Cell) (k θ : ℝ) (v w : Flow S) (F G : Flux S) (d ξ : ℝ),
    Island.admissible S k θ → F.movingSteady k θ v → G.movingSteady k θ w → F.reading G d ξ →
    let α := k^2*S.a^2
    let A := S.R*S.Q
    let J := S.insetMean k
    let l := S.minimumGain k θ
    let z := max 0 (d+ξ)
    let W := |F.spread k|+|G.spread k|
    (∀ ζ, Island.transverse v ζ → Island.transverse w ζ →
      F.spreadBounds k ζ ∧ G.spreadBounds k ζ ∧
      (0 < spreadRate S k ζ →
        2*spreadRate S k ζ*|F.contrast G| ≤ (ζ+2*α)*max (F.spread k) (G.spread k) ∧
        (ζ+2*α)*max (F.spread k) (G.spread k) ≤ (ζ+2*α)*(A^2-S.labelSquare k)) ∧
      ∀ ν, limited v ν → limited w ν →
        (3/S.factor θ^2-3*ν)*max 0 (|d|-ξ) ≤ (ζ+2*α)*S.boost k 0) ∧
    ∀ ω η, 0 ≤ ω → Island.transverse (v-crossed S k θ ω) η → Island.transverse (w-crossed S k θ (-ω)) η →
      let g := ω*l-η
      (4*α ≤ g → (g-4*α)*|F.spread k|+g*|G.spread k| ≤
        4*spreadCost S k (ω+η)*F.contrast G) ∧
      (4*A*z < l*W → ω ≤ max ((η+4*α)/l)
        (((η+4*α)*W+4*spreadCost S k η*z)/(l*W-4*A*z))) ∧
      ∀ ν, limited v ν → limited w ν →
        (4*α ≤ g → (g-2*α)*J ≤ capacity S ν*F.contrast G) ∧
        (0 < J → ω ≤ max ((η+4*α)/l) (((η+2*α)*J+capacity S ν*z)/(l*J)))

def VoltageDecisionTarget : Prop :=
  ∀ (S : Cell) (k θ : ℝ) (v w : Flow S) (F G : Flux S) (d : ℝ),
    Island.admissible S k θ → S.reversalRange k θ → k*S.R ≤ 1/50 →
    F.movingSteady k θ v → G.movingSteady k θ w → F.reading G d (3*S.R^2/2000) →
    (∀ ζ, Island.transverse v ζ → Island.transverse w ζ → ζ*S.R^2 ≤ S.a^2/10000 →
      d < 9*S.R^2/4000) ∧
    ∀ ω η, 1/8 ≤ ω → η ≤ ω/5 → Island.transverse (v-crossed S k θ ω) η →
      Island.transverse (w-crossed S k θ (-ω)) η → limited v (2*ω) → limited w (2*ω) →
        9*S.R^2/4000 < d

end Fusion.Transport
