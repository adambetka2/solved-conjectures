module

public import Fusion.Transport.WaveCone

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Wave

open Island CellTest Geometry

variable {B : FlightBox} {S : Cell} {F : Flux S} {k θ q r b p t β ω M : ℝ} {w z : ℝ × ℝ}

variable {C δ x y ω₁ ω₂ : ℝ}

def minimumSlope (B : FlightBox) (C : ℝ) := exp (-C)*floorTime B/2

def maximumSlope (B : FlightBox) (C : ℝ) := exp C*radius B

theorem min_pos (B : FlightBox) (C : ℝ) : 0 < minimumSlope B C :=
  half_pos (mul_pos (exp_pos _) (time_pos B))

theorem max_pos (B : FlightBox) (C : ℝ) : 0 < maximumSlope B C :=
  mul_pos (exp_pos _) (radius_pos B)

theorem angle_cap {V Z u : ℝ} (hC : 0 < C) (ht : floorTime B ≤ V) (hu : V ≤ radius B)
    (hz : |Z| ≤ C) (hx : |u| ≤ cone B C) (hr : |r| ≤ cone B C)
    (hs : |b| ≤ B.K*cone B C) : |u+(r*V+b*Z)| ≤ 1 := by
  have hp := B.layer
  have hv := (time_pos B).trans_le ht
  have hd := (cone_range B hC).1
  refine le_trans (b := cone B C+(cone B C*radius B+B.K*cone B C*C))
    ((abs_add_le ..).trans (add_le_add hx ((abs_add_le ..).trans ?_))) ?_
  · rw [abs_mul,abs_mul,abs_of_pos hv]
    exact add_le_add (mul_le_mul hr hu hv.le hd.le) (mul_le_mul hs hz (abs_nonneg _) (by positivity))
  · rw [show cone B C+(cone B C*radius B+B.K*cone B C*C) =
        (1+radius B+B.K*C)*cone B C by ring,cone,mul_div_cancel₀ _ (by have := radius_pos B; positivity)]

theorem short_interval {V D Z u : ℝ} (hC : 0 < C) (ht : floorTime B ≤ V) (hu : V ≤ radius B)
    (hz : |Z| ≤ C) (hd : |D| ≤ C) (hx : |u| ≤ cone B C) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hs : |b| ≤ B.K*cone B C) (hp : 0 < p) (hβ : 0 < β) (ho : ω₁ ≤ ω₂)
    (h₁ : |p*ω₁| ≤ cone B C*β) (h₂ : |p*ω₂| ≤ cone B C*β) :
    let T := fun ω => exp (-q*D)*sin (u+(p*ω/β*V+b*Z))
    minimumSlope B C*p*(ω₂-ω₁) ≤ β*(T ω₂-T ω₁) ∧
    β*(T ω₂-T ω₁) ≤ maximumSlope B C*p*(ω₂-ω₁) := by
  intro T
  have hv := (time_pos B).trans_le ht
  let f (ω : ℝ) := u+(p*ω/β*V+b*Z)
  have he (ω : ℝ) (hw : |p*ω| ≤ cone B C*β) : |f ω| ≤ 1 := by
    refine angle_cap hC ht hu hz hx ?_ hs
    rw [abs_div,abs_of_pos hβ,div_le_iff₀ hβ]
    exact hw
  have hm : f ω₁ ≤ f ω₂ := by
    unfold f
    gcongr
  have hh : β*(f ω₂-f ω₁) = V*(p*(ω₂-ω₁)) := by
    unfold f
    field_simp
    ring
  have h₀ : |-q*D| ≤ C := by
    rw [abs_mul,abs_neg,abs_of_nonneg hq.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hq.2).trans hd
  have hl := exp_le_exp.mpr (abs_le.mp h₀).1
  have hr := exp_le_exp.mpr (abs_le.mp h₀).2
  obtain ⟨hl',hr'⟩ := sine_interval (he ω₁ h₁) (he ω₂ h₂) hm
  have hn := mul_nonneg hp.le (sub_nonneg.mpr ho)
  have h₃ : floorTime B*(p*(ω₂-ω₁)) ≤ β*(f ω₂-f ω₁) := by
    rw [hh]
    exact mul_le_mul_of_nonneg_right ht hn
  have h₄ : β*(f ω₂-f ω₁) ≤ radius B*(p*(ω₂-ω₁)) := by
    rw [hh]
    exact mul_le_mul_of_nonneg_right hu hn
  have h₆ := (sub_nonneg.mpr hm)
  have h₇ := mul_le_mul_of_nonneg_left (mul_le_mul hl hl' (div_nonneg h₆ (by norm_num))
    (exp_pos _).le) hβ.le
  have h₈ := mul_le_mul_of_nonneg_left (mul_le_mul hr hr'
    ((div_nonneg h₆ (by norm_num)).trans hl') (exp_pos _).le) hβ.le
  change _ ≤ β*(exp (-q*D)*sin (f ω₂)-exp (-q*D)*sin (f ω₁)) ∧
    β*(exp (-q*D)*sin (f ω₂)-exp (-q*D)*sin (f ω₁)) ≤ _
  unfold minimumSlope maximumSlope
  constructor
  · linarith only [h₇,mul_le_mul_of_nonneg_left h₃ (exp_pos (-C)).le]
  · linarith only [h₈,mul_le_mul_of_nonneg_left h₄ (exp_pos C).le]

end Wave

end Fusion.Transport
