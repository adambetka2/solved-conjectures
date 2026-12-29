module

public import Fusion.Transport.Island

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open CellTest Geometry

namespace Island

abbrev Flow (S : Cell) := Rect S → ℝ × ℝ

variable {S : Cell}

def limited (v : Flow S) (ν : ℝ) : Prop :=
  0 ≤ ν ∧ ∀ z, (v z).1^2+(v z).2^2 ≤ ν^2*(z.1.val^2+z.2.val^2)

def crossed (S : Cell) (k θ ω : ℝ) : Flow S := fun z =>
  let t := ω*√(heightSq k z.1 z.2)*strength k θ z.1 z.2
  (t*z.2.val,t*z.1.val)

def advection (v : Flow S) (u : Test) (z : Rect S) : ℝ :=
  (((v z).1+(v z).2)*deriv (diagonal z.1 z.2 1 u) 0 +
    ((v z).1-(v z).2)*deriv (diagonal z.1 z.2 (-1) u) 0)/2

def moving (k θ : ℝ) (v : Flow S) (u : Test) (z : Rect S) : ℝ :=
  generator k θ u z + advection v u z

def current (k : ℝ) (v : Flow S) (z : Rect S) : ℝ :=
  z.2.val*(v z).1+z.1.val*(v z).2-2*k^2*S.a^2*(z.1.val+z.2.val)^2

def probe (b x : ℝ) : ℝ := if b = 0 then x else (1-exp (-b*x))/b

def capacity (S : Cell) (ν : ℝ) : ℝ :=
  let J := max (S.R^2) (S.Q^2)
  (17+4*ν)*S.R^2*S.Q^2*J+S.a^2*(13*J^2+2*S.R^2*S.Q^2)

def rate (S : Cell) (θ ν b : ℝ) : ℝ :=
  3/S.factor θ^2-3*ν+3*b*S.a^2

end Island

open Island

variable {S : Cell}

def Flux.movingSteady (F : Flux S) (k θ : ℝ) (v : Flow S) : Prop :=
  ∀ u : Test, ContDiff ℝ 2 u →
    Integrable (moving k θ v u) (F.heat : Measure (Rect S)) ∧
    F.output u = bentInput S k (fun x y => u (x,y)) +
      ∫ z, moving k θ v u z ∂(F.heat : Measure (Rect S))

def Flux.labelMoment (F : Flux S) : ℝ := F.output (fun z => z.1*z.2)

def Cell.labelInput (S : Cell) (k : ℝ) : ℝ := bentInput S k (fun x y => x*y)

def Cell.exposureFloor (S : Cell) (k ν : ℝ) : ℝ :=
  bentInput S k (fun x y => (S.R^4-x^4)*(S.Q^4-y^4)) / capacity S ν

def Cell.boost (S : Cell) (k b : ℝ) : ℝ :=
  probe (-b) (S.diameterSq+k^2*S.diameterSq^2) -
    bentInput S k (fun x y => probe (-b) (Island.radius k x y))

def MomentTarget : Prop :=
  ∀ (S : Cell) (k θ : ℝ) (v : Flow S) (F : Flux S), F.movingSteady k θ v →
    F.output (fun _ => 1) = 1 ∧ F.labelMoment - S.labelInput k =
      ∫ z, current k v z ∂(F.heat : Measure (Rect S))

def DriftTarget : Prop :=
  ∀ (S : Cell) (k θ ν : ℝ) (v : Flow S), Island.admissible S k θ → limited v ν →
    (Continuous v → ∃ F : Flux S, F.movingSteady k θ v) ∧
    ∀ F : Flux S, F.movingSteady k θ v →
      0 < capacity S ν ∧ 0 ≤ S.exposureFloor k ν ∧ S.exposureFloor k ν ≤ F.weighted ∧
      ∀ b : ℝ, 0 ≤ b → 0 ≤ rate S θ ν b →
        3*S.a^2*load F.heat + rate S θ ν b*F.weighted ≤ S.boost k b

def ReversalTarget : Prop :=
  ∀ (S : Cell) (k θ ω η : ℝ) (v w : Flow S), Island.admissible S k θ → 0 ≤ ω →
    limited (v-crossed S k θ ω) η → limited (w-crossed S k θ (-ω)) η →
    ∀ F G : Flux S, F.movingSteady k θ v → G.movingSteady k θ w →
      let ν := ω+η
      let g := ω*√(1-curvature k S.R S.Q)/S.factor θ-η
      let α := k^2*S.a^2
      ∀ b : ℝ, 0 ≤ b → 0 < rate S θ ν b → 4*α ≤ g →
        (g-2*α)*S.exposureFloor k ν ≤ (F.labelMoment-G.labelMoment)/2 ∧
        (F.labelMoment-G.labelMoment)/2 ≤ (ν+2*α)*S.boost k b / rate S θ ν b

end Fusion.Transport
