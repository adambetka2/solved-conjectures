module

public import Fusion.Transport.SwirlFlow

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

def diffusionCap (R Q K : ℝ) : ℝ := R^2+Q^2+K^2

def velocityCap (R Q Ω K : ℝ) : ℝ :=
  (6+Ω)*(R+Q)+K^2*(R+Q)/(R^2+Q^2)

def plateCost (R Q Ω K : ℝ) : ℝ :=
  3*diffusionCap R Q K+velocityCap R Q Ω K*(R+Q)

def plateThreshold (R Q Θ Ω K l : ℝ) : ℝ :=
  max ((14+K^2/(R^2+Q^2))/gainFloor R Q Θ)
    (8*plateCost R Q Ω K/(gainFloor R Q Θ*l^2))

def plateDecay (R Q Θ K l : ℝ) : ℝ :=
  gainFloor R Q Θ*l^2/(16*diffusionCap R Q K)

def plateFactor (R Q Ω K : ℝ) : ℝ :=
  4+plateCost R Q Ω K*(R^2+Q^2)/(2*diffusionCap R Q K*(min R Q)^2)

end Island

open Island

def PlateLossTarget : Prop :=
  ∀ R Q Θ Ω K l : ℝ, 0 < R → 0 < Q → 0 ≤ Θ → 0 ≤ Ω → 0 < K → 0 < l →
    0 < plateDecay R Q Θ K l ∧ 0 < plateFactor R Q Ω K ∧ 0 < plateThreshold R Q Θ Ω K l ∧
    ∀ (S : Cell) (F : Flux S) (k θ e β ω : ℝ),
      S.R = R → S.Q = Q → S.a ≤ K → Island.admissible S k θ → θ ≤ Θ → S.insidePad k l →
      F.turns k θ e β ω Ω → plateThreshold R Q Θ Ω K l ≤ β →
      1-F.leader e ≤ plateFactor R Q Ω K * exp (-(plateDecay R Q Θ K l)*β)

def QuadraticLossTarget : Prop :=
  ∀ R Q Θ Ω K l : ℝ, 0 < R → 0 < Q → 0 ≤ Θ → 0 ≤ Ω → 0 < K → 0 < l →
    ∃ C : ℝ, 0 < C ∧
    ∀ (S : Cell) (F : Flux S) (k θ e β ω : ℝ),
      S.R = R → S.Q = Q → S.a ≤ K → Island.admissible S k θ → θ ≤ Θ → S.insidePad k l →
      F.turns k θ e β ω Ω → β^2*(1-F.leader e) ≤ C

end Fusion.Transport
