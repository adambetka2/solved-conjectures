module

public import Fusion.Transport.SpotWindow
public import Fusion.Transport.ClosedStrip

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open Geometry CellTest Gate

variable {S : Cell} {F : Flux S} {k θ Θ ρ σ t H : ℝ}

def spotCost (R Q Θ ρ : ℝ) : ℝ := 36*peakStrip R Q Θ ρ*Q^2/ρ

theorem spot_nonneg (R Q Θ : ℝ) (hρ : 0 < ρ) : 0 ≤ spotCost R Q Θ ρ :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) (sq_nonneg _)) hρ.le

theorem hot_quiet (k θ : ℝ) (hρ : 0 < ρ) (hb : σ = 1 ∨ σ = -1)
    (hp : 0 < H) (z : Rect S) (hx : S.R*H < |z.1.val*z.2.val-t|) :
    generator k θ (hot S k θ ρ σ t H) z = 0 := by
  have he := spot_quiet S.span hb hp hx
  have hu := test_smooth S.span S.depth hρ σ k θ
  rw [generator,hot,parallel_mark hu,perpendicular_mark hu (spot_smooth _ _ _ _),
    he.eq_of_nhds,he.deriv_eq,he.deriv.deriv_eq]
  simp

theorem spot_error (ha : admissible S k θ) (ht : θ ≤ Θ) (hρ : 0 < ρ)
    (hb : σ = 1 ∨ σ = -1) (hp : 0 < H) (hH : H ≤ S.Q) (t : ℝ) (z : Rect S) :
    |generator k θ (hot S k θ ρ σ t H) z| ≤
      spotCost S.R S.Q Θ ρ*(S.a/H)^2 * density t (S.R*H) z := by
  have hd := spot_nonneg S.R S.Q Θ hρ
  rcases le_or_gt |z.1.val*z.2.val-t| (S.R*H) with hx | hx
  · have hh := kernel_half (mul_pos S.span hp) hx
    have hu := test_smooth S.span S.depth hρ σ k θ
    have hf := spot_smooth S.R σ t H
    have hm : 0 ≤ peakStrip S.R S.Q Θ ρ := le_max_left _ _
    have hδ : 0 < H/2 := by positivity
    have hi := local_error (u := hot S k θ ρ σ t H)
      (mul_nonneg hm (sq_nonneg (1+S.Q/(H/2)))) ha hρ
      (fun x y hzero => by simp [hot,marked,test,fraction,hzero])
      (fun x y hl hr hv => ⟨by
        rw [hot,parallel_mark hu,parallel_zero ha hρ (branch_sign hb) hl hr hv,zero_mul],
        mark_bound_point ha ht hρ hb hδ hf (fun v =>
          ⟨by rw [abs_of_nonneg (spot_range _ _ _ _ _).1]; exact (spot_range _ _ _ _ _).2,
          label_rates S.span hb hδ _ _ v⟩) hl hr⟩) z
    have hq := S.depth
    have ha' : 1+S.Q/(H/2) ≤ 3*(S.Q/H) := by
      field_simp
      linarith
    have he := pow_le_pow_left₀ (by positivity) ha' 2
    have hj : (1+S.Q/(H/2))^2 ≤
        18*(S.Q/H)^2*kernel t (S.R*H) (z.1.val*z.2.val) := by
      linarith only [he,mul_le_mul_of_nonneg_left hh (sq_nonneg (S.Q/H))]
    refine hi.trans ?_
    have hk := mul_le_mul_of_nonneg_left hj
      (by positivity : 0 ≤ (2*S.a^2*peakStrip S.R S.Q Θ ρ/ρ)*(z.1.val^2+z.2.val^2))
    unfold spotCost density
    simp only [div_eq_mul_inv] at hk ⊢
    linarith only [hk]
  · rw [hot_quiet k θ hρ hb hp z hx,abs_zero]
    exact mul_nonneg (by positivity) (density_pos _ _ _)

theorem spot_budget (ha : admissible S k θ) (ht : θ ≤ Θ) (hs : F.curvedSteady k θ)
    (hρ : 0 < ρ) (hb : σ = 1 ∨ σ = -1) (hp : 0 < H) (hH : H ≤ S.Q)
    (hc : blur S.R S.Q Θ*S.a ≤ H) (t : ℝ) :
    |F.output (hot S k θ ρ σ t H) - bentInput S k (fun x y => hot S k θ ρ σ t H (x,y))| ≤
      spotCost S.R S.Q Θ ρ*(S.a/H)^2 * (heatCap S.R S.Q Θ * envelope S k t (S.R*H)) := by
  obtain ⟨hi,he⟩ := hs _ (hot_smooth S k θ hρ σ t H)
  rw [he,add_sub_cancel_left]
  refine abs_integral_le_integral_abs.trans ((integral_mono hi.abs
    ((density_integrable F t (S.R*H)).const_mul _) (spot_error ha ht hρ hb hp hH t)).trans ?_)
  rw [integral_const_mul]
  obtain ⟨hu,hd⟩ := label_resolution ha.2.2.1 ht hH hc
  have hh := F.localized_heat ha hs t (mul_pos S.span hp) hu hd
  exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right
    (heat_le S ha.2.2.1 ht) (envelope_range _ _ _ _).1))
    (mul_nonneg (spot_nonneg _ _ _ hρ) (sq_nonneg _))

def focusScale (R Q Θ ρ s q : ℝ) : ℝ :=
  max (blur R Q Θ) (√(512*q*spotCost R Q Θ ρ*heatCap R Q Θ/s))

theorem focus_charge {s q h : ℝ} (hn : 0 ≤ Θ) (hρ : 0 < ρ) (hs : 0 < s) (hq : 1 ≤ q)
    (hp : 0 < H) (hc : focusScale S.R S.Q Θ ρ s q*S.a ≤ H) (hh : 0 < h) :
    spotCost S.R S.Q Θ ρ*(S.a/H)^2 * (heatCap S.R S.Q Θ * (64*q*h)) ≤ s*h/8 := by
  have hu := spot_nonneg S.R S.Q Θ hρ
  have hv := heat_pos S.span S.depth hn
  have hq' := zero_lt_one.trans_le hq
  have hd := S.layer
  have he := (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le).trans hc
  have hl := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,sq_sqrt (by positivity),div_mul_eq_mul_div,div_le_iff₀ hs] at hl
  rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hl hh.le]

end Island

end Fusion.Transport
