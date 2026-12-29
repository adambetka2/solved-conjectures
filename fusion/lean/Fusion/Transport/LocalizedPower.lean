module

public import Fusion.Transport.HeatWeight

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Geometry

variable {S : Cell} {F : Flux S} {k θ d : ℝ}

theorem Island.envelope_range (S : Cell) (k t d : ℝ) :
    0 ≤ envelope S k t d ∧ envelope S k t d ≤ 1 := by
  have hh : Continuous fun x => kernel t d (sampleLabel S k x) :=
    (kernel_smooth _ _).continuous.comp (label_continuous S k)
  have he := S.incident_compare hh (continuous_const (y := 1)) fun _ _ => kernel_one _ _ _
  rw [Cell.incident_const] at he
  exact ⟨S.incident_floor hh (fun _ _ => (kernel_pos _ _ _).le),he⟩

theorem Flux.localized_heat (ha : Island.admissible S k θ) (hs : F.curvedSteady k θ) (t : ℝ)
    (hd : 0 < d) (hm : d ≤ S.diameterSq) (hc : 32*(S.factor θ^2*S.diameterSq)*S.a^2 ≤ d^2) :
    localHeat F t d ≤ S.factor θ^2*S.diameterSq * envelope S k t d := by
  let u := marked (barrier S k) (kernel t d)
  have hu : ContDiff ℝ 2 u := marked_smooth (barrier_smooth S k) (kernel_smooth t d)
  obtain ⟨hi,he⟩ := hs u hu
  have ho := F.output_compare (continuous_const (y := 0)) hu.continuous fun x y hx hy =>
    mul_nonneg (barrier_value ha hx hy).1 (kernel_pos _ _ _).le
  rw [F.curved_const hs,he] at ho
  have h₁ : bentInput S k (fun x y => u (x,y)) ≤ 2*S.diameterSq * envelope S k t d := by
    let g (x : ℝ) := kernel t d (sampleLabel S k x)
    have hg : Continuous g := (kernel_smooth t d).continuous.comp (label_continuous S k)
    change _ ≤ 2*S.diameterSq * S.incident g
    rw [← S.incident_scale]
    refine S.incident_compare (hu.continuous.comp (S.bent_continuous k))
      ((continuous_const (y := 2*S.diameterSq)).mul hg) ?_
    intro x hx
    obtain ⟨hl,hr⟩ := ha.2.2.2 x hx
    exact mul_le_mul_of_nonneg_right (barrier_value ha hl hr).2 (kernel_pos _ _ _).le
  have h₂ := integral_mono hi ((density_integrable F t d).const_mul _) (barrier_error ha t hd hm hc)
  rw [integral_const_mul] at h₂
  change _ ≤ -(2/S.factor θ^2)*localHeat F t d at h₂
  have he' : (2/S.factor θ^2)*localHeat F t d ≤ 2*S.diameterSq * envelope S k t d :=
    by linarith only [h₁,h₂,ho]
  have hp := zero_lt_one.trans_le (S.factor_one ha.2.2.1)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at he'
  linarith only [he']

theorem localized_power : LocalizedTarget := by
  intro S F k θ ha hs t d hd hm B hc
  have he := F.localized_heat ha hs t hd hm hc
  refine ⟨he,?_⟩
  obtain ⟨hi,ho⟩ := hs (focus t d) (focus_smooth _ _)
  change F.output _ = envelope S k t d + _ at ho
  rw [ho,add_sub_cancel_left]
  refine abs_integral_le_integral_abs.trans ((integral_mono hi.abs
    ((density_integrable F t d).const_mul _) (focus_error ha t hd hm)).trans ?_)
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 7*S.a^2/d^2)).trans ?_
  exact le_of_eq (by unfold B; ring)

end Fusion.Transport
