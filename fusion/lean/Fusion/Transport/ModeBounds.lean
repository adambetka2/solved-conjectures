module

public import Fusion.Transport.ModeAction
public import Fusion.Transport.ModeWindow

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Angular

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {S : Cell} {F G : Flux S}
    {k θ β ω ω₁ ω₂ p P t z x a b r w M C m₀ κ δ d c ν ζ : ℝ}
    {q v A u y L : ℝ}

theorem mode_interval (hβ : 0 < β) (h₁ : |p*ω₁| ≤ δ*β) (h₂ : |p*ω₂| ≤ δ*β)
    (hr : r ∈ Icc (p*ω₁/β) (p*ω₂/β)) : |r| ≤ δ := by
  obtain ⟨hl,hu⟩ := hr
  rw [abs_le]
  exact ⟨le_trans ((le_div_iff₀ hβ).mpr (by linarith [(abs_le.mp h₁).1])) hl,
    hu.trans ((div_le_iff₀ hβ).mpr (abs_le.mp h₂).2)⟩

theorem ModeControl.prediction (h : ModeControl B S k m₀ C)
    (hb : B.contains S k θ) (hc : 0 < C) (hu : 0 < u) (hu' : u ≤ 1) (hd : 0 < d)
    (hp : 0 < P) (ht : tuned B S k z (u^2) d P p)
    (hβ : 1 ≤ β) (ha : S.a*√β*P ≤ tolerance B m₀ C u d*β) (hw : ω₁ ≤ ω₂)
    (h₁ : |P*ω₁| ≤ tolerance B m₀ C u d*β) (h₂ : |P*ω₂| ≤ tolerance B m₀ C u d*β) :
    let D := p*fold S.w P*(ω₂-ω₁)
    let W := fun ω => Wave.prediction S k θ β ω p (sampleLabel S k z)
    d/2*D ≤ β*(W ω₂-W ω₁) ∧ β*(W ω₂-W ω₁) ≤ slopeCost B m₀ C/u*D := by
  have he := ht.positive hu hp
  have hβ' := zero_lt_one.trans_le hβ
  have hh := ht.scales hu hp ha h₁
  have hj := (ht.scales hu hp ha h₂).2
  have hδ := (tolerance_range B h.track.tilt hc hu hd).2.1
  let f (r : ℝ) := sensitivity B S k z p (θ,S.a^2*p^2/β,r,S.a^2*p/β)
  have hf : Continuous f := incident_family S
    (profile_family B S k θ z p (S.a^2*p^2/β) (S.a^2*p/β))
  have hl (r : ℝ) (hr : r ∈ Icc (p*ω₁/β) (p*ω₂/β)) :
      d/2*fold S.w P ≤ f r ∧ f r ≤ slopeCost B m₀ C/u*fold S.w P :=
    h.window hb hc hu hu' hd hp ht (close_actual hb hβ he hδ hh.1
      (mode_interval hβ' hh.2 hj hr))
  have ho := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw he.le) hβ'.le
  have hb₁ := intervalIntegral.integral_mono_on (μ := volume) ho intervalIntegrable_const
    (hf.intervalIntegrable _ _) fun r hr => (hl r hr).1
  have hb₂ := intervalIntegral.integral_mono_on (μ := volume) ho
    (hf.intervalIntegrable _ _) intervalIntegrable_const fun r hr => (hl r hr).2
  rw [intervalIntegral.integral_const,smul_eq_mul] at hb₁ hb₂
  dsimp only
  rw [← prediction_integral hb hβ' he hw z]
  constructor
  · exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left hb₁ hβ'.le)
  · exact (mul_le_mul_of_nonneg_left hb₂ hβ'.le).trans_eq (by field_simp)

end Angular

end Fusion.Transport
