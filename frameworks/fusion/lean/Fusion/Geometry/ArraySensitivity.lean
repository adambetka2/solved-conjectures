module

public import Fusion.Geometry.ArrayPlacement

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open Strip

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}
variable {d q l D a α K β₀ w₀ : ℝ}
variable {Y y₀ y₁ τ C : ℝ} {μ : Landing c} {g H H' : ℝ → ℝ}
variable {B : FlightBox} {E M V : ℝ}
variable {L U κ m R : ℝ}
variable {n : ℕ} {Y₀ Z₀ : Fin n → ℝ}

theorem spot_ratio (O : Optic) (hs : 0 < s) (hq : 0 ≤ q) (hd : d ≤ 16*q) :
    O.spotRate s q ≤ 4*O.spotRate s d := by
  have hw := O.smear
  have hh : √(s+d) ≤ 4*√(s+q) := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith⟩
  rw [spotRate,spotRate,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ s^2*O.w),
    show 0 ≤ s^3 by positivity]

theorem pair_weaken (hl : 0 < L) (hu : 0 < U) (hs : 0 < O.scattering β)
    (p : O.pairLaw Ω r β γ L U) : O.pairLaw Ω r β γ (L/4) (4*U) := by
  refine ⟨p.1,?_⟩
  intro j hj H H' hh
  obtain ⟨ha,hb,hc,hd⟩ := p.2 j hj H H' hh
  refine ⟨ha,hb,?_,?_⟩
  · intro y z hy hz
    obtain ⟨h₁,h₂⟩ := hc y z hy hz
    have hh := O.peak_pos hs
    constructor <;> linarith only [h₁,h₂,mul_pos hl hh,mul_pos hu hh]
  intro y hy
  obtain ⟨h₁,h₂⟩ := hd y hy
  have ht := O.spot_pos hs (O.gap j y)
  exact ⟨by linarith only [h₁,mul_pos hu ht],fun h => by linarith only [h₂ h,mul_pos hl ht]⟩

theorem array_sensitivity (hl : 0 < L) (hu : 0 < U) (hs : 0 < O.scattering β)
    (hr : 0 ≤ r) (ht : 1024*O.H.R*r ≤ O.w^2) (p : O.pairLaw Ω r β γ L U) :
    O.arrayLaw Ω r β γ (L/4) (4*U) := by
  intro n h hn hh he
  let d := O.H.R*(r/n+h)
  have hp := O.H.span
  have hd : 0 ≤ d := by unfold d; positivity
  constructor
  · obtain ⟨Y,hy,hw⟩ := array_hit hn hr p.1.1 ht hh he
    refine ⟨Y,hy,?_⟩
    intro j hj
    obtain ⟨i,hi⟩ := hw j hj
    refine ⟨i,?_⟩
    intro Z hz H H' hH
    obtain ⟨hv,hg⟩ := hi Z hz
    have hc := ((p.2 j hj H H' hH).2.2.2 (Z i) (hz.1 i)).2 hv
    have hm := O.spot_ratio hs hd (d := O.gap j (Z i)) (by unfold d at *; linarith only [hg,hd])
    linarith only [hc,mul_le_mul_of_nonneg_left hm hl.le]
  intro Y hy
  obtain ⟨j,hj,Z,hz,hg⟩ := array_gap hn hr p.1.1 hh he hy
  refine ⟨j,hj,Z,hz,?_⟩
  intro H H' hH i
  have hc := ((p.2 j hj H H' hH).2.2.2 (Z i) (hz.1 i)).1
  have hv : 0 ≤ O.gap j (Z i) := abs_nonneg _
  have hm := O.spot_ratio hs hv (d := d) (by unfold d; linarith only [hg i,hv])
  linarith only [hc,mul_le_mul_of_nonneg_left hm hu.le]

end Fusion.Geometry.Optic
