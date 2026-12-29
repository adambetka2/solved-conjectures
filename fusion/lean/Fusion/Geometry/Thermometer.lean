module

public import Fusion.Geometry.ThermalPair

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set Real Transport Island

namespace Optic

variable (O : Optic) {n : ℕ}

def installed (y : Fin n → ℝ) := ∀ i, y i ∈ O.extent

def placement (h : ℝ) (y z : Fin n → ℝ) := O.installed z ∧ ∀ i, |z i-y i| ≤ h

def arrayLaw (Ω r β γ L U : ℝ) :=
  ∀ (n : ℕ) (h : ℝ), 0 < n → 0 ≤ h → 1024*O.H.R*h ≤ O.w^2 →
    let S := O.spotRate (O.scattering β) (O.H.R*(r/n+h))
    (∃ y : Fin n → ℝ, O.installed y ∧
      ∀ j ∈ O.band r, ∃ i, ∀ z, O.placement h y z →
        ∀ H H', O.paired Ω j β γ H H' → L*S ≤ H' (z i)-H (z i)) ∧
    ∀ y : Fin n → ℝ, O.installed y → ∃ j ∈ O.band r, ∃ z, O.placement h y z ∧
      ∀ H H', O.paired Ω j β γ H H' → ∀ i, |H' (z i)-H (z i)| ≤ U*S

end Optic

def ThermometerTarget : Prop :=
  Optic.realizable ∧ ∀ R Ω α : ℝ, 0 < R → 0 ≤ Ω → α ∈ Ioc 0 (R/100) →
    ∃ L U K β₀ w₀ : ℝ, 0 < L ∧ 0 < U ∧ 1 < K ∧ 1 ≤ β₀ ∧ w₀ ∈ Ioc 0 (R/256) ∧
      ∀ (O : Optic) β γ r, O.eligible R α K β₀ w₀ β γ r →
        O.pairLaw Ω r β γ L U ∧ O.arrayLaw Ω r β γ L U

end Fusion.Geometry
