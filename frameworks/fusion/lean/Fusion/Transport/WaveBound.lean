module

public import Fusion.Transport.WaveTransfer

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry

variable {B : FlightBox} {S : Cell} {F : Flux S} {k θ q r b p t β ω M : ℝ} {w z : ℝ × ℝ}

variable {U V : Bundle} {C e : ℝ} {d : Flight.DriveRange} {v : Flow S}

def fallback (B : FlightBox) (C : ℝ) :=
  (2+2*rapidFloor B.R B.Q B.Θ B.K)*(1+2*C)

theorem inactive_bound (hc : covers B M C) (hb : B.contains S k θ)
    (hd : d.valid) (hf : F.movingSteady k θ v) (hu : 1 ≤ d.β)
    (ha : S.a^2*p^2 ≤ M*d.β) (hr : |p*d.ω| ≤ M*d.β) (t : ℝ)
    (hl : d.β < 2*d.ν ∨ d.β < 2*rapidFloor B.R B.Q B.Θ B.K) :
    d.β*|F.wave p t-prediction S k θ d.β d.ω p t| ≤ fallback B C*(1+d.ν+|p| *d.ζ) := by
  have he := (abs_sub _ _).trans (add_le_add (wave_cap hf p t)
    (prediction_cap hb (hc.fits hb hu ha hr) t))
  have hi := hd.2.2.1
  have hw := hd.2.2.2
  have hp := rapid_floor_pos B.R B.Q B.K B.guide
  have hg : d.β ≤ (2+2*rapidFloor B.R B.Q B.Θ B.K)*(1+d.ν+|p| *d.ζ) := by
    rcases hl with h|h <;> linarith only [h,hi,hp,mul_nonneg hp.le hi,
      mul_nonneg (abs_nonneg p) hw,mul_nonneg hp.le (mul_nonneg (abs_nonneg p) hw)]
  rw [fallback,mul_right_comm]
  exact mul_le_mul hg he (abs_nonneg _) (by positivity)

end Wave

open Island CellTest Geometry Wave

theorem rough_wave : RoughWaveTarget := by
  intro B M hm
  obtain ⟨A,hA,h⟩ := rapid_cap B hm
  obtain ⟨C,hC,hc⟩ := price_cap B M
  refine ⟨max (refined B A) (fallback B C),lt_max_of_lt_left (refined_pos B hA),?_⟩
  intro S F k θ d v p t hb hd hs hu hw hv hf ha hr
  have hn := hd.2.2.1
  have hz := hd.2.2.2
  have hx : 0 ≤ 1+d.ν+|p| *d.ζ := by positivity
  by_cases hg : 2*d.ν ≤ d.β ∧ 2*rapidFloor B.R B.Q B.Θ B.K ≤ d.β
  · have a : Active B F k θ d v := ⟨hb,hd,hw,hv,hf,hg.1,hg.2⟩
    exact (active_bound hA h a hs hu ha hr t).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
  have hl : d.β < 2*d.ν ∨ d.β < 2*rapidFloor B.R B.Q B.Θ B.K := by
    by_cases h₁ : 2*d.ν ≤ d.β
    · exact Or.inr (lt_of_not_ge (fun h₂ => hg ⟨h₁,h₂⟩))
    exact Or.inl (lt_of_not_ge h₁)
  exact (inactive_bound hc hb hd hf hu ha hr t hl).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hx)

theorem wave_bound : WaveTarget := by
  intro B M hm
  obtain ⟨C,hC,h⟩ := rough_wave B M hm
  refine ⟨C,hC,?_⟩
  intro S F k θ β ω p t hb ht hu ha hr
  have hd := nominal_valid ht.2.1 ω
  simpa only [nominal,mul_zero,add_zero,mul_one] using
    h S F k θ _ _ p t hb hd rfl hu ht.2.2.1 (hd.nominal S k θ) ht.2.2.2 ha hr

end Fusion.Transport
