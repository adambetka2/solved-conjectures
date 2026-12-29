module

public import Fusion.Transport.AxisSpread

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Axis

variable {S : Cell} {K : Coefficients S} {F : Flux S} {θ Θ x R a : ℝ}

def slope (a x : ℝ) : ℝ := angle a x * (x / √(a^2+x^2))

theorem slope_range (ha : 0 < a) (hx : |x| ≤ R) :
    0 ≤ slope a x ∧ slope a x ≤ angle a R ∧
    slope a x * (a^2/(a^2+x^2)) ≤ 1 := by
  have hp : 0 < a^2+x^2 := by positivity
  have ht : |x / √(a^2+x^2)| ≤ 1 := by
    rw [abs_div, abs_of_pos (sqrt_pos_of_pos hp),div_le_one (sqrt_pos_of_pos hp)]
    exact abs_le_sqrt (by nlinarith)
  have he : slope a x ≤ |angle a x| :=
    (le_abs_self _).trans (by rw [slope,abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ht)
  refine ⟨?_,he.trans (angle_bound ha hx),?_⟩
  · rcases le_total 0 x with h | h
    · exact mul_nonneg (angle_nonneg ha h) (by positivity)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (arsinh_nonpos_iff.mpr (div_nonpos_of_nonpos_of_nonneg h ha.le))
        (div_nonpos_of_nonpos_of_nonneg h (by positivity))
  · refine (mul_le_mul_of_nonneg_right (he.trans (angle_small ha x))
      (by positivity : 0 ≤ a^2/(a^2+x^2))).trans ?_
    field_simp
    nlinarith only [sq_nonneg (a-|x|),sq_abs x,sq_nonneg x,sq_nonneg a]

theorem square_split (ha : 0 < a) (r h x : ℝ) :
    projected a r h 0 x (fun t => angle a t^2) =
      2 * ((a^2+r*x^2)/(a^2+x^2)) + 2*h*slope a x -
      2*(1-r)*(slope a x*(a^2/(a^2+x^2))) := by
  rw [projected_square ha,projected_angle ha,slope]
  ring

theorem projected_excess (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hk : K.guided θ) (hv : K.V = 0)
    (z : Rect S) :
    K.applyX (fun t => angle S.a t^2) z - K.applyY (fun t => angle S.a t^2) z ≤
      4*Θ*(z.1.val^2+z.2.val^2) + 4*Θ*(S.N+S.M)*z.2.val^2 := by
  have ha := S.layer
  have hh := hθ.trans ht
  have hw := (K.range z).2.1
  obtain ⟨hδ,_,_,hy⟩ := rate_bound hθ ht hk z
  obtain ⟨h₁,h₂,_⟩ := slope_range ha (abs_le.mpr z.1.property)
  obtain ⟨h₃,h₄,h₅⟩ := slope_range ha (abs_le.mpr z.2.property)
  change _ ≤ S.N at h₂
  change _ ≤ S.M at h₄
  have hd := (angle_diffusivity ha hw z.1).2
  have he := (angle_diffusivity ha hw z.2).1
  have hi := mul_le_mul hy (add_le_add h₂ h₄) (add_nonneg h₁ h₃) (by positivity)
  have hl := mul_nonneg (sub_nonneg.mpr hw)
    (mul_nonneg h₁ (by positivity : 0 ≤ S.a^2/(S.a^2+z.1.val^2)))
  have hr := mul_le_of_le_one_right (sub_nonneg.mpr hw) h₅
  obtain ⟨hu,hv'⟩ := Coefficients.motionless hv z
  rw [Coefficients.applyX,Coefficients.applyY,hu,hv',square_split ha,square_split ha]
  linarith only [hδ,hd,he,hi,hl,hr]

def surcharge (S : Cell) (Θ : ℝ) : ℝ := Θ*(S.N+S.M)*S.factor Θ^2

theorem surcharge_nonneg (S : Cell) (hh : 0 ≤ Θ) : 0 ≤ surcharge S Θ :=
  mul_nonneg (mul_nonneg hh (add_nonneg S.N_pos.le S.M_pos.le)) (sq_nonneg _)

theorem projected_delta (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hk : K.guided θ) (hv : K.V = 0)
    (z : Rect S) :
    K.applyX (fun t => angle S.a t^2) z - K.applyY (fun t => angle S.a t^2) z ≤
      4*Θ*(z.1.val^2+z.2.val^2) + surcharge S Θ * K.applyY (fun t => t^2) z := by
  refine (projected_excess hθ ht hk hv z).trans (add_le_add_right ?_ _)
  have hf := zero_lt_one.trans_le (S.factor_one (hθ.trans ht))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (y_dissipation hθ ht hk hv z)
    (surcharge_nonneg S (hθ.trans ht)))
  unfold surcharge
  field_simp

theorem delta_output (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hk : K.guided θ) (hv : K.V = 0)
    (hs : F.steady K) (hm : S.m = 0) (hc : S.c = 0) :
    F.outX (fun t => angle S.a t^2) - F.outY (fun t => angle S.a t^2) ≤
      S.momentX + 4*Θ*reserve S.R S.Q Θ + surcharge S Θ * F.outY (fun t => t^2) := by
  have hf := (angle_smooth S.a).pow 2
  obtain ⟨ix,hx⟩ := Flux.steady_x hs hf
  obtain ⟨iy,hy⟩ := Flux.steady_y hs hf
  obtain ⟨iy',hy'⟩ := Flux.steady_y (g := fun t => t^2) hs (contDiff_id.pow 2)
  have hi := F.weighted_integrable.const_mul (4*Θ)
  have hj := iy'.const_mul (surcharge S Θ)
  have he := integral_mono (ix.sub iy) (hi.add hj) (projected_delta hθ ht hk hv)
  simp only [Pi.sub_apply,Pi.add_apply] at he
  rw [integral_sub ix iy,integral_add hi hj,integral_const_mul,integral_const_mul,
    ← Flux.weighted] at he
  have hz : angle S.a 0 = 0 := by simp [angle]
  simp [Cell.sourceY,hm,hc,hz,Cell.incident_const] at hy hy'
  have hu := mul_le_mul_of_nonneg_left (weighted_le hθ ht hk hv hs)
    (show 0 ≤ 4*Θ by have := hθ.trans ht; positivity)
  rw [hx,hy,hy',Cell.momentX]
  linarith only [hu,he]

end Axis

end Fusion.Transport
