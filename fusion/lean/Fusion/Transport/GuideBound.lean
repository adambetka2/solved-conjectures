module

public import Fusion.Transport.LogLoss

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

variable {S : Cell} {K : Coefficients S} {F : Flux S} {θ Θ : ℝ}

theorem Coefficients.motionless (hv : K.V = 0) (z : Rect S) :
    K.driftX z = 0 ∧ K.driftY z = 0 :=
  ⟨abs_nonpos_iff.mp ((K.range z).2.2.2.1.trans hv.le),
    abs_nonpos_iff.mp ((K.range z).2.2.2.2.trans hv.le)⟩

namespace Axis

theorem factor_le (S : Cell) (h : θ ≤ Θ) : S.factor θ ≤ S.factor Θ :=
  add_le_add_right (mul_le_mul_of_nonneg_right h (by unfold Cell.diameterSq; positivity)) _

theorem radial_le (F : Flux S) (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hv : K.V = 0) :
    F.radial θ K.V ≤ reserve S.R S.Q Θ := by
  rw [Flux.radial,hv]
  simp only [mul_zero,zero_mul,add_zero]
  have he := zero_lt_one.trans_le (S.factor_one hθ)
  change _ ≤ S.factor Θ ^ 2 * S.diameterSq / 4
  have hd : 0 ≤ S.diameterSq := by unfold Cell.diameterSq; positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ he.le (factor_le S ht) 2) hd) (by norm_num)

theorem weighted_le (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hk : K.guided θ)
    (hv : K.V = 0) (hs : F.steady K) :
    F.weighted ≤ reserve S.R S.Q Θ := (Flux.radial_bound hθ hk hs).trans (radial_le F hθ ht hv)

theorem rate_bound (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hk : K.guided θ) (z : Rect S) :
    1 - K.weight z ≤ Θ*(z.1.val^2+z.2.val^2) ∧
    |K.variation z| ≤ 2*Θ*(z.1.val^2+z.2.val^2) ∧
    -2*Θ*z.1.val^2 ≤ K.variation z ∧ K.variation z ≤ 2*Θ*z.2.val^2 := by
  have hd : 0 < 1 + θ*(z.1.val^2+z.2.val^2) := by positivity
  have hr : 0 ≤ K.weight z := by rw [(hk z).1]; positivity
  have hw := (K.range z).2.1
  have hp : θ*K.weight z^2 ≤ Θ :=
    (mul_le_of_le_one_right hθ (by simpa using pow_le_pow_left₀ hr hw 2)).trans ht
  have hm := mul_le_mul_of_nonneg_right hp (sq_nonneg z.1.val)
  have hn := mul_le_mul_of_nonneg_right hp (sq_nonneg z.2.val)
  have ht' := hθ.trans ht
  have hx : 0 ≤ θ*K.weight z^2*z.1.val^2 := by positivity
  have hy : 0 ≤ θ*K.weight z^2*z.2.val^2 := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · have he : 1 - K.weight z = θ*K.weight z*(z.1.val^2+z.2.val^2) := by
      rw [(hk z).1]
      field_simp
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hθ hw).trans ht) (by positivity)
  · rw [abs_le,(hk z).2]
    constructor <;> linarith only [hm,hn,hx,hy]
  · rw [(hk z).2]
    linarith only [hm,hy]
  · rw [(hk z).2]
    linarith only [hn,hx]

theorem projected_budget (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hk : K.guided θ) (hv : K.V = 0)
    (z : Rect S) :
    |K.applyX (angle S.a) z| ≤ (3*Θ)*(z.1.val^2 + z.2.val^2) ∧
    -(6*Θ*S.N)*(z.1.val^2 + z.2.val^2) ≤ K.applyX (fun t => angle S.a t ^ 2) z := by
  have ha := S.layer
  have hn := S.N_pos
  have hw := (K.range z).2.1
  obtain ⟨hh,hv',_⟩ := rate_bound hθ ht hk z
  have hx : |K.applyX (angle S.a) z| ≤ (3*Θ)*(z.1.val^2 + z.2.val^2) := by
    refine (projected_bound ha hw _ _ _).trans ?_
    rw [(Coefficients.motionless hv z).1, abs_zero, zero_div]
    linarith
  refine ⟨hx,?_⟩
  have hg : |angle S.a z.1 * K.applyX (angle S.a) z| ≤ S.N * ((3*Θ)*(z.1.val^2+z.2.val^2)) := by
    rw [abs_mul]
    exact mul_le_mul (angle_bound ha (abs_le.mpr z.1.property)) hx (abs_nonneg _) hn.le
  have hr : 0 ≤ K.weight z := by rw [(hk z).1]; positivity
  have hp := hr.trans (angle_diffusivity ha hw z.1).1
  unfold Coefficients.applyX at *
  rw [projected_square ha]
  linarith only [hp,(abs_le.mp hg).1]

theorem signed_moment (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hk : K.guided θ) (hv : K.V = 0)
    (hs : F.steady K) :
    |F.outX (angle S.a) - S.incident (angle S.a)| ≤ 3*Θ*reserve S.R S.Q Θ ∧
    S.momentX - F.outX (fun t => angle S.a t ^ 2) ≤ 6*Θ*S.N*reserve S.R S.Q Θ := by
  have h := hθ.trans ht
  have hn := S.N_pos
  have hw := weighted_le hθ ht hk hv hs
  obtain ⟨hi,hl⟩ := Flux.steady_x hs (angle_smooth S.a)
  obtain ⟨hj,hr⟩ := Flux.steady_x hs ((angle_smooth S.a).pow 2)
  constructor
  · rw [hl,add_sub_cancel_left]
    refine abs_integral_le_integral_abs.trans ((integral_mono hi.abs
      (F.weighted_integrable.const_mul (3*Θ)) (fun z => (projected_budget hθ ht hk hv z).1)).trans ?_)
    rw [integral_const_mul, ← Flux.weighted]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  · have he := integral_mono (F.weighted_integrable.const_mul (-(6*Θ*S.N))) hj
      (fun z => (projected_budget hθ ht hk hv z).2)
    rw [integral_const_mul, ← Flux.weighted] at he
    rw [hr,Cell.momentX]
    linarith only [he,mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 6*Θ*S.N)]

end Axis

end Fusion.Transport
