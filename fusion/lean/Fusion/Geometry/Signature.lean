module

public import Fusion.Geometry.Diagnostic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Transport Set

namespace Pulse

variable (P : Pulse)

def profile (d : ℝ) : ℝ :=
  if P.p = 1 then transverse P.a₀ P.R P.b d else grazing P.a₀ P.R P.b d

def small (d : ℝ) : ℝ :=
  if P.w = 0 then P.profile d / (if P.p = 1 then 2 else 4)
  else scaled P.w P.profile d / (if P.p = 1 then 4 else 8)

def large (d : ℝ) : ℝ :=
  if P.w = 0 then (if P.p = 1 then 2 else 3) * P.profile d
  else (if P.p = 1 then 4 else 9) * scaled P.w P.profile d

end Pulse

def SignatureTarget : Prop :=
  (∀ P : Pulse, (P.p = 1 ∨ P.p = 2) → ∀ d : ℝ,
    P.small d ≤ P.scale d ∧ P.scale d ≤ P.large d ∧ (0 < d → 0 < P.small d)) ∧
  ∀ (D : Hardware) (S : Section) (B : Limits) (J : Access) (r : ℝ),
    D.box S → D.clear S → S.ready J r → (D.P.p = 1 ∨ D.P.p = 2) →
    B.baseline (Pulse.ratio S * D.P.large (J.total + S.T * S.M)) + D.upperCost S B < 0 →
    D.lowerCost S B < B.baseline (D.P.small (J.total + S.obstruction r) / Pulse.ratio S) →
      D.separates S B J r

end Fusion.Geometry
