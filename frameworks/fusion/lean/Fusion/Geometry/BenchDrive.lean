module

public import Fusion.Geometry.ReversalBench

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

namespace Drive

variable (D : Drive) (H : Bench) (c : Cell)

def plausible (g ω : ℝ) (E : ElectricField) : Prop :=
  ∃ ρ : ℝ, 0 ≤ ρ ∧ D.near c E (axialField g) ρ ∧ D.scale * √D.metric * ρ ≤ ω/8

def highReading (ω d : ℝ) : Prop :=
  7*H.R^2/4000 < d ∧ (1/8 ≤ ω → 9*H.R^2/4000 < d)

def discharge (v w : Flow c) (P : ℝ → Prop) : Prop :=
  ∀ F G q r, H.report D.B v F q → H.report D.B w G r → P (H.signal q r)

def live (g : ℝ) : Prop :=
  let ω := D.scale * g / D.ℓ
  (∀ e, |e| = 1 → H.outcome D.B (D.flow c e (axialField g))) ∧
  (∀ e, |e| = 1 → ∀ E, D.plausible c g ω E →
    Continuous (D.flow c e E) → H.outcome D.B (D.flow c e E)) ∧
  ∀ E E', D.plausible c g ω E → D.plausible c g ω E' →
    D.discharge H c (D.flow c 1 E) (D.flow c (-1) E') (highReading H ω)

def reference : Prop :=
  (∀ e, |e| = 1 → H.outcome D.B (D.flow c e (axialField 0))) ∧
  D.discharge H c (D.flow c 1 (axialField 0)) (D.flow c (-1) (axialField 0))
    (fun d => d < 7*H.R^2/4000 ∧ d < 9*H.R^2/4000) ∧
  ∀ Φ, Differentiable ℝ Φ →
    D.discharge H c (D.flow c 1 (D.planar 0 Φ)) (D.flow c (-1) (D.planar 0 Φ))
      (fun d => d < 9*H.R^2/4000)

end Drive

def BenchDriveTarget : Prop :=
  ∀ (H : Bench) (D : Drive) (c : Cell), H.ready → H.setting D.B → D.ℓ = H.ℓ → H.matched D.B c →
    D.reference H c ∧ ∀ g, 1/10 ≤ D.scale * g / D.ℓ → D.live H c g

end Fusion.Geometry
