module

public import Fusion.Geometry.Power

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Set

structure Growth where
  f : ℝ
  t₀ : ℝ
  horizon : ℝ
  normal : 0 ≤ f
  tangent : 0 ≤ t₀
  bounded : 0 ≤ horizon

namespace Growth

variable (G : Growth) (P : Pulse) (S : Section) (B : Access) (τ : ℝ → ℝ)

def expand (ρ : ℝ) (hr : 0 ≤ ρ) : Section :=
  { S with
    F := S.F + G.f * ρ
    T := S.T + G.t₀ * ρ
    normal := add_nonneg S.normal (mul_nonneg G.normal hr)
    tangent := add_nonneg S.tangent (mul_nonneg G.tangent hr) }

def feasible : Set ℝ :=
  {ρ | ∃ hr : 0 ≤ ρ, ρ ≤ G.horizon ∧ P.fits (G.expand S ρ hr) ∧
    P.mountable (G.expand S ρ hr) B τ}

def limits (r v : ℝ) : Prop :=
  (r = P.cap - S.I - S.extreme S.M ∧ v = G.f + G.t₀ * S.M) ∨
  (∃ t ∈ Icc 0 S.M, r = P.allowance τ t + S.I - S.extreme t ∧ v = G.f + G.t₀ * t) ∨
  (∃ m k : ℝ, -S.M ≤ k ∧ k ≤ m ∧ m ≤ S.M ∧ B.along m k + 2 * B.across m k ≤ 4 * B.N ∧
    r = P.allowance τ |m| + P.allowance τ |k| - 2 * B.total + B.along m k + B.across m k -
      S.L * (m - k) - S.T * (|m| + |k|) ∧ v = G.t₀ * (|m| + |k|))

def cuts : Set ℝ :=
  insert G.horizon {z | ∃ r v, G.limits P S B τ r v ∧ 0 < v ∧ z = r / v}

def endpoint : ℝ := sInf (G.cuts P S B τ)

end Growth

def GrowthTarget : Prop :=
  ∀ (G : Growth) (P : Pulse) (S : Section) (B : Access) (τ : ℝ → ℝ),
    B.total ≤ S.F → (∀ t ∈ Icc 0 S.M, 0 ≤ τ t) → P.fits S → P.mountable S B τ →
    G.feasible P S B τ = Icc 0 (G.endpoint P S B τ) ∧
      IsGreatest (G.feasible P S B τ) (G.endpoint P S B τ)

end Fusion.Geometry
