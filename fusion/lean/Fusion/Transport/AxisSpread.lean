module

public import Fusion.Transport.AxisClearance

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Axis

open CellTest

variable {S : Cell} {K : Coefficients S} {F : Flux S} {θ Θ : ℝ}

def sideTrace (F : Flux S) (f : ℝ → ℝ) : ℝ := trace F.plus f + trace F.minus f

theorem out_expand (F : Flux S) (f : ℝ → ℝ) (he : f (-S.Q) = f S.Q) :
    F.outY f = sideTrace F f + F.escape*f S.Q := by
  rw [Flux.outY,he,Flux.escape,sideTrace]
  ring

theorem label_variance (hv : K.V = 0) (hs : F.steady K) (hm : S.m = 0) (hc : S.c = 0) :
    F.output (fun z => (z.1*z.2)^2) = 2*S.a^2*F.weighted := by
  have he := (label_motion hs hv (p := fun t => t^2) (contDiff_id.pow 2)).law
  have hh : input S (fun z => (z.1*z.2)^2) = 0 := by
    simp [input,Cell.sourceY,hm,hc,Cell.incident_const]
  rw [Flux.net,hh,sub_zero] at he
  have hd : deriv (fun z : ℝ => z^2) = fun z => 2*z := by ext; simp
  rw [hd] at he
  have hg (x : ℝ) : deriv (fun z : ℝ => 2*z) x = 2 := by simp
  simp only [hg,integral_const_mul] at he
  rw [he, ← Flux.weighted]
  ring

theorem raw_sides (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hk : K.guided θ) (hv : K.V = 0)
    (hs : F.steady K) (hm : S.m = 0) (hc : S.c = 0) :
    sideTrace F (fun y => y^2) ≤ 2*S.a^2*reserve S.R S.Q Θ/S.R^2 := by
  have hv' := label_variance hv hs hm hc
  have hh := trace_nonneg F.high (fun x => sq_nonneg (x*S.Q))
  have hl := trace_nonneg F.low (fun x => sq_nonneg (x*(-S.Q)))
  have he (P : FiniteMeasure (Segment S.Q)) (x : ℝ) :
      trace P (fun y => (x*y)^2) = x^2 * trace P (fun y => y^2) := by
    simp only [mul_pow,trace_scale]
  rw [Flux.output,he,he,neg_sq] at hv'
  rw [le_div_iff₀ (sq_pos_of_pos S.span), sideTrace]
  have hw := weighted_le hθ ht hk hv hs
  linarith only [hv',hh,hl,mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ 2*S.a^2)]

theorem square_sides (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hk : K.guided θ) (hv : K.V = 0)
    (hs : F.steady K) (hm : S.m = 0) (hc : S.c = 0) :
    sideTrace F (fun y => angle S.a y ^ 2) ≤ 2*reserve S.R S.Q Θ/S.R^2 := by
  have ha := S.layer
  have he (P : FiniteMeasure (Segment S.Q)) :
      trace P (fun y => angle S.a y ^ 2) ≤ (1 / S.a^2)*trace P (fun y => y^2) := by
    rw [← trace_scale]
    apply trace_mono P ((angle_smooth S.a).continuous.pow 2)
      (show Continuous (fun y : ℝ => 1 / S.a^2*y^2) from continuous_const.mul (continuous_id.pow 2))
    intro y _
    have hl := pow_le_pow_left₀ (abs_nonneg _) (angle_small ha y) 2
    rw [sq_abs,div_pow,sq_abs] at hl
    exact hl.trans (le_of_eq (by ring))
  have hs' := add_le_add (he F.plus) (he F.minus)
  rw [← mul_add, ← sideTrace, ← sideTrace] at hs'
  refine hs'.trans ((mul_le_mul_of_nonneg_left (raw_sides hθ ht hk hv hs hm hc)
    (by positivity : 0 ≤ 1/S.a^2)).trans (le_of_eq ?_))
  have := S.span
  field_simp

theorem y_dissipation (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hk : K.guided θ) (hv : K.V = 0)
    (z : Rect S) :
    4/S.factor Θ^2 * z.2.val^2 ≤ K.applyY (fun t => t^2) z := by
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  have he : z.1.val^2+z.2.val^2 ≤ S.diameterSq :=
    add_le_add (sq_le_sq.mpr (hx.trans (le_abs_self _))) (sq_le_sq.mpr (hy.trans (le_abs_self _)))
  have hp : 0 < 1+θ*(z.1.val^2+z.2.val^2) := by positivity
  have hf : 1+θ*(z.1.val^2+z.2.val^2) ≤ S.factor Θ :=
    (add_le_add_right (mul_le_mul_of_nonneg_left he hθ) _).trans (factor_le S ht)
  have hr : 1/S.factor Θ ≤ K.weight z := by
    rw [(hk z).1]
    exact one_div_le_one_div_of_le hp hf
  have hh : K.weight z = K.weight z^2 * (1+θ*(z.1.val^2+z.2.val^2)) := by
    rw [(hk z).1]
    field_simp
  have hd := hp.trans_le hf
  have hu := pow_le_pow_left₀ (by positivity) hr 2
  rw [div_pow,one_pow] at hu
  rw [Coefficients.applyY,projected_raw,(hk z).2,(Coefficients.motionless hv z).2,
    show 4/S.factor Θ^2 = 4*(1/S.factor Θ^2) by ring]
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg z.2.val),congrArg
    (· * z.2.val^2) hh, sq_nonneg S.a,show 0 ≤ θ*K.weight z^2*z.1.val^2*z.2.val^2 by positivity]

end Axis

end Fusion.Transport
