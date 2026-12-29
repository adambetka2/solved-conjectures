module

public import Fusion.Transport.DispersionOrigin
public import Fusion.Transport.DispersionTail

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Geometry

namespace Dispersion

variable {B : FlightBox} {S : Cell} {F : Flux S} {k θ e β ω p M C : ℝ}

theorem Tuned.total (h : Tuned B M F k θ e β ω p) (hC : 0 < C) (hc : Covered B M C) (t : ℝ) :
    |F.wave p t-prediction S k θ e β ω p t| ≤ (1+C)*(1-F.leader e) +
      fee B M C*(F.weighted + β^2*F.lowHeat B.l) := by
  let f := signal B k θ S.a e β ω p t
  let v := swirl S k θ e β ω
  let g (z : Rect S) := (z.1.val^2+z.2.val^2)+β^2*Flight.small B.l z
  have h₁ := F.weighted_integrable
  have h₂ := (Flight.small_int B.l F).const_mul (β^2)
  have he : Integrable g (F.heat : Measure (Rect S)) := h₁.add h₂
  have hh : ‖∫ z, moving k θ v f z ∂(F.heat : Measure (Rect S))‖ ≤
      ∫ z, fee B M C*g z ∂(F.heat : Measure (Rect S)) :=
    norm_integral_le_of_norm_le (he.const_mul _)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact h.local_rate hC hc t z)
  rw [Real.norm_eq_abs,integral_const_mul] at hh
  unfold g at hh
  rw [integral_add h₁ h₂,integral_const_mul] at hh
  refine (abs_sub_le _ (F.output f) _).trans (add_le_add (h.outlet hc t) ?_)
  unfold f
  rw [(h.field.2.2.2 _ (signal_smooth _ _ _ _ _ _ _ _ _)).2,h.input,add_sub_cancel_left]
  exact hh

end Dispersion

open Dispersion

theorem dispersion_bound : DispersionTarget := by
  intro B M hM
  obtain ⟨C,hC,hc⟩ := cover B M
  obtain ⟨A,hA,h⟩ := dominant_face B.R B.Q B.Θ B.Ω B.K B.l
    B.span B.depth B.guide B.drive B.layer B.pad
  obtain ⟨D,hD,hd⟩ := cubic_tail B
  have hp := fee_pos B M hC
  refine ⟨(1+C)*A+fee B M C*(A+D),by positivity,?_⟩
  intro S F k θ e β ω p t hb hf hu hw ht
  have hz : Tuned B M F k θ e β ω p := ⟨hb,hf,axes_band hb hf hM hu hw ht⟩
  have hh := hd S F k θ e β ω hb hf
  obtain ⟨hi,hj⟩ := h S F k θ e β ω hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
    hb.2.2.2.2.1 hb.2.2.2.2.2 hf
  refine (mul_le_mul_of_nonneg_left (hz.total hC hc t) hf.2.1).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hi hh) hp.le,
    mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 1+C)]

end Fusion.Transport
