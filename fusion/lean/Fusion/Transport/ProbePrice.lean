module

public import Fusion.Transport.ProbeSequence

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Geometry

namespace Probe

variable {B : FlightBox} {S : Cell} {E : Experiment} {F : Flux S}
    {k θ δ D ω ω₀ j p t h a x y u I : ℝ} {n : ℕ}

namespace Experiment

variable {T : Table S}

variable {A c : ℝ}

def tolerance (E : Experiment) (A p : ℝ) :=
  E.β*(E.ε+p*E.ρ)+A*(1+E.ν+p*E.ζ)

def full (E : Experiment) (a D : ℝ) (n : ℕ) :=
  (D*E.error)^n*E.Ω+2*E.floor a D

theorem error_pos (hd : E.valid B) : 0 < E.error := by
  have := hd.fast
  have := hd.2.2.2.2.1
  have := hd.2.2.2.2.2.2.1
  unfold error
  positivity

theorem scale_pos (hd : E.valid B) (ha : 0 < a) : 0 < E.scale a := by
  have := hd.fast
  unfold scale
  positivity

theorem floor_pos (hd : E.valid B) (ha : 0 < a) (hD : 0 < D) : 0 < E.floor a D := by
  have := hd.fast
  have := hd.2.2.2.2.2.1
  have := hd.2.2.2.2.2.2.2
  have := error_pos hd
  have := scale_pos hd ha
  unfold floor
  positivity

theorem radius_bounds (hd : E.valid B) (ha : 0 < a) (hD : 0 < D) (n : ℕ) :
    0 ≤ E.radius a D n ∧ E.radius a D n ≤ E.Ω ∧ E.radius a D n ≤ E.full a D n := by
  have := hd.2.1
  have := floor_pos hd ha hD
  have := error_pos hd
  exact ⟨by unfold radius; positivity,min_le_left _ _,min_le_right _ _⟩

theorem frequency_bounds (hd : E.valid B) (ha : 0 < a) (hδ : 0 < δ) (D : ℝ) (n : ℕ) :
    let p := E.frequency a δ D n
    let r := E.radius a D n
    0 < p ∧ p*max r (E.scale a) = δ*E.β ∧
      p*r ≤ δ*E.β ∧ a*√E.β*p ≤ δ*E.β ∧ p*E.h ≤ δ := by
  intro p r
  have hs := scale_pos hd ha
  have hp := hd.fast
  have he : 0 < p := by unfold p frequency; positivity
  have hh : p*max r (E.scale a) = δ*E.β := div_mul_cancel₀ _ (by positivity)
  have ht := (mul_le_mul_of_nonneg_left (le_max_right r (E.scale a)) he.le).trans_eq hh
  have hl := (mul_le_mul_of_nonneg_left (le_max_left (a*√E.β) (E.β*E.h)) he.le).trans ht
  have hr := (mul_le_mul_of_nonneg_left (le_max_right (a*√E.β) (E.β*E.h)) he.le).trans ht
  refine ⟨he,hh,(mul_le_mul_of_nonneg_left (le_max_left _ _) he.le).trans_eq hh,?_,?_⟩
  · rw [mul_comm]; exact hl
  · exact le_of_mul_le_mul_right (by linarith only [hr]) hp

theorem converge (hd : E.valid B) (ha : 0 < a) (hD : 0 < D)
    (ht : D*E.error ≤ 1/2) (n : ℕ) :
    D*(E.error*max (E.radius a D n) (E.scale a)+(E.β*E.ρ+E.ζ)) ≤ E.full a D (n+1) := by
  have hs := scale_pos hd ha
  have hp := mul_pos hD (error_pos hd)
  have hf := floor_pos hd ha hD
  obtain ⟨hr,_,he⟩ := radius_bounds hd ha hD n
  have hh : max (E.radius a D n) (E.scale a) ≤ E.full a D n+E.scale a :=
    max_le (he.trans (le_add_of_nonneg_right hs.le)) (le_add_of_nonneg_left (hr.trans he))
  have h₁ := mul_le_mul_of_nonneg_left hh hp.le
  have h₂ := mul_le_mul_of_nonneg_right ht hf.le
  rw [full,pow_succ]
  unfold full at h₁
  unfold floor at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem charge (hd : E.valid B) (hA : 0 < A) (hc : 0 < c) (hδ : δ ≤ 1)
    (hD : 0 < D) (hh : 1+A ≤ c*D*δ) (hp : 0 < p)
    (he : p*x = δ*E.β) :
    E.tolerance A p ≤ c*p*(D*(E.error*x+(E.β*E.ρ+E.ζ))) := by
  have hb := hd.fast
  have hε := hd.2.2.2.2.1
  have hρ := hd.2.2.2.2.2.1
  have hν := hd.2.2.2.2.2.2.1
  have hζ := hd.2.2.2.2.2.2.2
  have h₀ : E.β*E.error = E.β*E.ε+1+E.ν := by
    rw [error,mul_add,mul_div_cancel₀ _ hb.ne',add_assoc]
  have h₁ : E.tolerance A p ≤ (1+A)*(E.β*E.error+p*(E.β*E.ρ+E.ζ)) := by
    rw [tolerance,h₀]
    linarith only [hν,mul_nonneg hA.le (mul_nonneg hb.le hε),mul_nonneg hp.le hζ,
      mul_nonneg (mul_nonneg hA.le hp.le) (mul_nonneg hb.le hρ)]
  have h₂ := hh.trans (mul_le_of_le_one_right (mul_pos hc hD).le hδ)
  have hr := error_pos hd
  refine h₁.trans ?_
  rw [mul_add]
  refine (add_le_add (mul_le_mul_of_nonneg_right hh (by positivity))
    (mul_le_mul_of_nonneg_right h₂ (by positivity))).trans_eq ?_
  linear_combination -c*D*E.error*he

end Experiment

end Probe

end Fusion.Transport
