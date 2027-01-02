module

public import Fusion.Transport.LocalizedPower

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Island CellTest Geometry

variable {S : Cell} {F : Flux S} {k θ Θ R Q t d σ H : ℝ}

namespace Island

def heatCap (R Q Θ : ℝ) : ℝ := (1+Θ*(R^2+Q^2))^2*(R^2+Q^2)

def blur (R Q Θ : ℝ) : ℝ := √(32*heatCap R Q Θ)/R

theorem heat_pos (hr : 0 < R) (hq : 0 < Q) (ht : 0 ≤ Θ) : 0 < heatCap R Q Θ := by
  unfold heatCap
  positivity

theorem blur_pos (hr : 0 < R) (hq : 0 < Q) (ht : 0 ≤ Θ) : 0 < blur R Q Θ :=
  div_pos (sqrt_pos_of_pos (mul_pos (by norm_num) (heat_pos hr hq ht))) hr

theorem heat_le (S : Cell) (hn : 0 ≤ θ) (ht : θ ≤ Θ) :
    S.factor θ^2*S.diameterSq ≤ heatCap S.R S.Q Θ := by
  have he : S.factor θ ≤ S.factor Θ :=
    add_le_add_right (mul_le_mul_of_nonneg_right ht (size_pos S).le) 1
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans (S.factor_one hn)) he 2) (size_pos S).le

theorem label_resolution (hn : 0 ≤ θ) (ht : θ ≤ Θ) (hH : H ≤ S.Q)
    (hc : blur S.R S.Q Θ*S.a ≤ H) :
    S.R*H ≤ S.diameterSq ∧ 32*(S.factor θ^2*S.diameterSq)*S.a^2 ≤ (S.R*H)^2 := by
  have hr := S.span
  have hp := S.layer
  have he := heat_pos S.span S.depth (hn.trans ht)
  have hh : √(32*heatCap S.R S.Q Θ)*S.a ≤ S.R*H := by
    unfold blur at hc
    rw [div_mul_eq_mul_div,div_le_iff₀ hr,mul_comm H] at hc
    exact hc
  have hs := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow,sq_sqrt (by positivity)] at hs
  constructor
  · unfold Cell.diameterSq
    linarith only [sq_nonneg (S.R-S.Q),mul_le_mul_of_nonneg_left hH hr.le,
      mul_pos S.span S.depth]
  · linarith only [hs,mul_le_mul_of_nonneg_right (heat_le S hn ht) (sq_nonneg S.a)]

theorem covered_trace (F : Flux S) (hb : σ = 1 ∨ σ = -1) (t d : ℝ) :
    trace (oriented F.plus F.minus σ) (fun y => kernel t d (σ*S.R*y)) ≤
      F.output (focus t d) := by
  have hx (P : FiniteMeasure (Segment S.Q)) (x : ℝ) :
      0 ≤ trace P (fun y => kernel t d (x*y)) := trace_nonneg P fun _ => (kernel_pos _ _ _).le
  have hy (P : FiniteMeasure (Segment S.R)) (y : ℝ) :
      0 ≤ trace P (fun x => kernel t d (x*y)) := trace_nonneg P fun _ => (kernel_pos _ _ _).le
  unfold Flux.output focus
  refine le_trans (b := trace F.plus (fun y => kernel t d (S.R*y)) +
    trace F.minus (fun y => kernel t d (-S.R*y))) ?_
      ((le_add_of_nonneg_right (hy F.high S.Q)).trans (le_add_of_nonneg_right (hy F.low (-S.Q))))
  rcases hb with rfl | rfl
  · simpa [oriented] using le_add_of_nonneg_right (a := trace F.plus
       (fun y => kernel t d (S.R*y))) (hx F.minus (-S.R))
  · simpa [oriented,show (-1:ℝ) ≠ 1 by norm_num] using le_add_of_nonneg_left (a := trace F.minus
       (fun y => kernel t d (-S.R*y))) (hx F.plus S.R)

end Island

theorem Flux.closed_focus (ha : Island.admissible S k θ) (ht : θ ≤ Θ) (hs : F.curvedSteady k θ)
    (hb : σ = 1 ∨ σ = -1) (hp : 0 < H) (hH : H ≤ S.Q) (hc : blur S.R S.Q Θ*S.a ≤ H)
    (y : ℝ) : F.closedBand σ (y-H) (y+H) ≤ 4 * envelope S k (σ*S.R*y) (S.R*H) := by
  let d := S.R*H
  let t := σ*S.R*y
  let f (z : ℝ) := kernel t d (σ*S.R*z)
  let P := oriented F.plus F.minus σ
  have hd : 0 < d := mul_pos S.span hp
  have hf : Continuous f := (kernel_smooth _ _).continuous.comp (continuous_const.mul continuous_id)
  have hn : ∀ z, 0 ≤ 2*f z := fun z => mul_nonneg (by norm_num) (kernel_pos _ _ _).le
  have h₁ : F.closedBand σ (y-H) (y+H) ≤ trace P (fun z => 2*f z) := by
    have hc' : Continuous (fun z => 2*f z) := continuous_const.mul hf
    refine (F.closed_upper σ _ _ (continuous_const.min hc') (fun z => le_min zero_le_one (hn z))
      ?_).trans (trace_mono P (continuous_const.min hc') hc' fun _ _ => min_le_right _ _)
    intro z hz hz'
    have hσ : |σ| = 1 := by rcases hb with rfl | rfl <;> norm_num
    have he : |σ*S.R*z-t| ≤ d := by
      unfold t d
      rw [← mul_sub,abs_mul,abs_mul,hσ,one_mul,abs_of_pos S.span]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) S.span.le
    exact min_eq_left (by change 1 ≤ 2*kernel t d (σ*S.R*z); linarith only [kernel_half hd he])
  rw [trace_scale] at h₁
  obtain ⟨hm,hc'⟩ := label_resolution ha.2.2.1 ht hH hc
  have he := (localized_power S F k θ ha hs t d hd hm hc').2
  have hh : 7*(S.factor θ^2*S.diameterSq)*S.a^2/d^2 ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    change 32*(S.factor θ^2*S.diameterSq)*S.a^2 ≤ d^2 at hc'
    linarith only [hc',sq_nonneg d]
  have hv := (le_abs_self _).trans (he.trans (mul_le_of_le_one_left
    (envelope_range S k t d).1 hh))
  have h₂ : trace P f ≤ F.output (focus t d) := covered_trace F hb t d
  change _ ≤ 4 * envelope S k t d
  linarith only [h₁,h₂,hv]

end Fusion.Transport
