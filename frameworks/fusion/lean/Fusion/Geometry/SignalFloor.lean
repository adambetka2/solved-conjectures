module

public import Fusion.Geometry.SignalRates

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

def lowerGain (R C : ℝ) :=
  min (credit R/1280) (min 1 (credit R)*coverageFactor R)*(C*contraction C)

def upperGain (B : FlightBox) := 128*(1/B.R^2*(1025*(magnify B)^2))

theorem lower_gain_pos (hr : 0 < r) (hc : 0 < C) : 0 < lowerGain r C := by
  have := credit_pos hr
  have := coverage_pos hr
  have := (contraction_range hc).1
  unfold lowerGain
  positivity

theorem upper_gain_pos (B : FlightBox) : 0 < upperGain B := by
  have := B.span
  have := zero_lt_one.trans_le (enlarge B)
  unfold upperGain
  positivity

variable (p : O.sample B j β V ω c F μ g)

include p

theorem sample.near_credit (hc : gains B C) (hC : 0 < C) (hD : 0 < D) (hd : reserves B D)
    (hy : y ∈ O.extent) (hv : O.crest j-O.plate j y ∈ Icc 0 (O.w^2/64)) :
    lowerGain B.R C*O.spotRate (O.scattering V) (O.gap j y) ≤
      O.benchMean j c y-heat μ g y+expense B D/β := by
  let s := O.scattering V
  have hs : 0 < s := p.scale
  have hh := credit_pos O.H.span
  have ht := (contraction_range hC).1
  have hi := O.spot_expand hC hs (abs_nonneg (O.crest j-O.plate j y))
  have ha := p.at_cut hv (mul_pos hC hs)
  rw [lowerGain,← p.span,mul_assoc]
  refine (mul_le_mul (min_le_left _ _) hi (mul_nonneg (mul_pos hC ht).le
    (O.spot_pos hs _).le) (by positivity)).trans ?_
  refine le_trans ?_ (p.floor hc hC hD hd hy)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha hh.le)
  exact le_of_eq (by ring)

theorem sample.core_credit (hc : gains B C) (hC : 0 < C) (hD : 0 < D) (hd : reserves B D)
    (hm : O.highest (O.benchMean j c) y₀) (hy : y ∈ O.extent) :
    lowerGain B.R C*O.peakRate (O.scattering V) ≤
      O.benchMean j c y₀-heat μ g y+expense B D/β := by
  let s := O.scattering V
  let r := C*s
  have hs : 0 < s := p.scale
  have hr : 0 < r := mul_pos hC hs
  have hh := credit_pos O.H.span
  have hu := coverage_pos O.H.span
  have ht := (contraction_range hC).1
  have hi := O.peak_expand hC hs
  have ha := p.coverage hm hy hr
  rw [lowerGain,← p.span,mul_assoc]
  refine (mul_le_mul (min_le_right _ _) hi (mul_nonneg (mul_pos hC ht).le
    (O.peak_pos hs).le) (by positivity)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ min 1 (credit O.H.R))).trans ?_
  rw [mul_add]
  have hb : O.benchMean j c y ≤ O.benchMean j c y₀ := hm.2 hy
  have hf := mul_le_of_le_one_left (sub_nonneg.mpr hb) (min_le_left (1:ℝ) (credit O.H.R))
  have hg := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (credit O.H.R))
    (mul_nonneg hr.le (O.mass_pos c (O.plate j y) r))
  have h := p.floor hc hC hD hd hy
  change credit O.H.R*(r*O.fieldMass c (O.plate j y) r) ≤ _ at h
  linarith only [hf,hg,h]

end Fusion.Geometry.Optic
