module

public import Fusion.Transport.Saddle

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

variable {S : Cell} {K : Coefficients S} {F : Flux S}

structure Control (K : Coefficients S) (F : Flux S) where
  loss : Rect S → ℝ
  rate : Rect S → ℝ
  loss_int : Integrable loss (F.heat : Measure (Rect S))
  rate_int : Integrable rate (F.heat : Measure (Rect S))
  attenuation : ∀ z, 1 - K.weight z ≤ loss z
  drift : ∀ z, 1 - K.weight z + |K.variation z| + K.V / S.a ≤ rate z

namespace Control

variable (U : Control K F)

def totalLoss : ℝ := ∫ z, U.loss z ∂(F.heat : Measure (Rect S))

def totalRate : ℝ := ∫ z, U.rate z ∂(F.heat : Measure (Rect S))

theorem x_bound (z : Rect S) : |K.applyX (angle S.a) z| ≤ U.rate z := by
  obtain ⟨_, hh, _, hx, _⟩ := K.range z
  exact (projected_bound S.layer hh _ _ _).trans ((add_le_add_right
    (div_le_div_of_nonneg_right hx S.layer.le) _).trans (U.drift z))

theorem y_bound (z : Rect S) : |K.applyY (angle S.a) z| ≤ U.rate z := by
  obtain ⟨_, hh, _, _, hy⟩ := K.range z
  refine (projected_bound S.layer hh _ _ _).trans ?_
  rw [abs_neg]
  exact (add_le_add_right (div_le_div_of_nonneg_right hy S.layer.le) _).trans (U.drift z)

theorem integrated {f : Rect S → ℝ} (B : ℝ) (hf : Integrable f (F.heat : Measure (Rect S)))
    (h : ∀ z, 2 * (1 - U.loss z - B * U.rate z) ≤ f z ∧ f z ≤ 2 * (1 + B * U.rate z)) :
    2 * (load F.heat - U.totalLoss - B * U.totalRate) ≤ ∫ z, f z ∂(F.heat : Measure (Rect S)) ∧
    (∫ z, f z ∂(F.heat : Measure (Rect S))) ≤ 2 * (load F.heat + B * U.totalRate) := by
  have hc : Integrable (fun _ => (1 : ℝ)) (F.heat : Measure (Rect S)) := integrable_const _
  have hcut : Integrable (fun z => 1 - U.loss z) (F.heat : Measure (Rect S)) := hc.sub U.loss_int
  have hr := U.rate_int.const_mul B
  have hl := integral_mono (((hc.sub U.loss_int).sub hr).const_mul 2) hf (fun z => (h z).1)
  have hu := integral_mono hf ((hc.add hr).const_mul 2) (fun z => (h z).2)
  change (∫ z, 2 * (1 - U.loss z - B * U.rate z) ∂(F.heat : Measure (Rect S))) ≤ _ at hl
  change _ ≤ (∫ z, 2 * (1 + B * U.rate z) ∂(F.heat : Measure (Rect S))) at hu
  rw [integral_const_mul, integral_sub hcut hr, integral_sub hc U.loss_int,
    integral_const, smul_eq_mul, mul_one, integral_const_mul] at hl
  rw [integral_const_mul, integral_add hc hr, integral_const, smul_eq_mul, mul_one,
    integral_const_mul] at hu
  exact ⟨hl,hu⟩

theorem certificate (hs : F.steady K) : F.records (U.totalRate / S.N) := by
  have hb : |∫ z, K.applyX (angle S.a) z ∂(F.heat : Measure (Rect S))| ≤ U.totalRate := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le U.rate_int
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact U.x_bound z)
  have he := Flux.signed_error hs hb
  have hpos := div_nonneg ((abs_nonneg _).trans hb) S.N_pos.le
  exact ⟨⟨load F.plus, load F.minus, F.escape, S.ideal, U.totalRate / S.N,
    load_nonneg _, load_nonneg _, F.escape_nonneg, hpos, Flux.balance hs, he⟩,
    rfl, rfl, rfl, rfl, rfl⟩

end Control

namespace Control

variable (U : Control K F)

theorem moments (hs : F.steady K) :
    F.captures (2 * (U.totalLoss + (S.N + S.M) * U.totalRate)) ∧
    2 * load F.heat ≤ S.N ^ 2 - S.momentX + 2 * (U.totalLoss + S.N * U.totalRate) ∧
    2 * load F.heat ≤ S.M ^ 2 - S.momentY + 2 * (U.totalLoss + S.M * U.totalRate) := by
  let f (t : ℝ) := angle S.a t ^ 2
  have hf : ContDiff ℝ 2 f := (angle_smooth S.a).pow 2
  have hn (r : ℝ) : f (-r) = angle S.a r ^ 2 := by simp [f, angle_neg]
  have hp (t : ℝ) : 0 ≤ f t := sq_nonneg _
  have hu (r t : ℝ) (ht : |t| ≤ r) : f t ≤ angle S.a r ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (angle_bound S.layer ht) 2
  have hX := Flux.outX_bound (f := f) (C := S.N ^ 2) hs rfl (hn S.R) hp (hu S.R)
  have hY := Flux.outY_bound (f := f) (C := S.M ^ 2) hs rfl (hn S.Q) hp (hu S.Q)
  have ⟨ix, hx⟩ := Flux.steady_x hs hf
  have ⟨iy, hy⟩ := Flux.steady_y hs hf
  have bx := U.integrated S.N ix fun z =>
    projected_square_bounds S.layer (K.range z).2.1 (U.attenuation z)
      (abs_le.mpr z.1.property) (U.x_bound z)
  have by' := U.integrated S.M iy fun z =>
    projected_square_bounds S.layer (K.range z).2.1 (U.attenuation z)
      (abs_le.mpr z.2.property) (U.y_bound z)
  change F.outX f = S.momentX + _ at hx
  change F.outY f = S.momentY + _ at hy
  unfold Flux.captures Cell.difference
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [hx, hy, bx, by', hX, hY]

def coarse (K : Coefficients S) (F : Flux S) : Control K F where
  loss _ := K.δ
  rate _ := K.errorRate
  loss_int := integrable_const _
  rate_int := integrable_const _
  attenuation z := by linarith [(K.range z).1]
  drift z := by
    unfold Coefficients.errorRate
    linarith [(K.range z).1, (K.range z).2.2.1]

theorem coarse_loss (K : Coefficients S) (F : Flux S) :
    (coarse K F).totalLoss = K.δ * load F.heat := by
  simp [totalLoss, coarse, integral_const, load, mul_comm]

theorem coarse_rate (K : Coefficients S) (F : Flux S) :
    (coarse K F).totalRate = K.errorRate * load F.heat := by
  simp [totalRate, coarse, integral_const, load, mul_comm]

end Control

theorem boundary_balance : BoundaryTarget := by
  intro S K F hs
  have hc := (Control.coarse K F).certificate hs
  have hm := (Control.coarse K F).moments hs
  rw [Control.coarse_loss, Control.coarse_rate] at hm
  rw [Control.coarse_rate] at hc
  change F.records (F.defect K) at hc
  obtain ⟨c, h₁, h₂, h₃, h₄, h₅⟩ := hc
  refine ⟨?_, c, h₁, h₂, h₃, h₄, h₅, c.plus_upper, c.minus_upper, c.plus_lower, c.minus_lower⟩
  have he := c.error
  rw [h₁, h₂, h₃, h₄, h₅] at he
  have hb : F.budget K = 2 * (K.δ * load F.heat +
      (S.N + S.M) * (K.errorRate * load F.heat)) := by
    unfold Flux.budget Coefficients.spreadRate
    ring
  refine ⟨Flux.balance hs, he, by rw [hb]; exact hm.1.1, by rw [hb]; exact hm.1.2, ?_, ?_⟩
  · unfold Coefficients.coercivity
    linarith only [hm.2.1]
  · unfold Coefficients.coercivity
    linarith only [hm.2.2]

theorem residence_bounds : ResidenceTarget := by
  intro S K F hs k hk hg
  let f (t : ℝ) := cosh (k * angle S.a t)
  have hf : ContDiff ℝ 2 f := (contDiff_const.mul (angle_smooth S.a)).cosh
  have hn (r : ℝ) : f (-r) = cosh (k * angle S.a r) := by simp [f, angle_neg]
  have hp (t : ℝ) : 0 ≤ f t := (cosh_pos _).le
  have hu (r t : ℝ) (ht : |t| ≤ r) : f t ≤ cosh (k * angle S.a r) := by
    rw [show f t = cosh (k * angle S.a t) from rfl, cosh_le_cosh, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left ((angle_bound S.layer ht).trans (le_abs_self _)) (abs_nonneg _)
  have hX := (Flux.outX_bound (f := f) (C := cosh (k * S.N)) hs rfl (hn S.R) hp (hu S.R)).2
  have hY := (Flux.outY_bound (f := f) (C := cosh (k * S.M)) hs rfl (hn S.Q) hp (hu S.Q)).2
  have ⟨ix, hx⟩ := Flux.steady_x hs hf
  have ⟨iy, hy⟩ := Flux.steady_y hs hf
  have hc : Integrable (fun _ => K.growth k) (F.heat : Measure (Rect S)) := integrable_const _
  have bx := integral_mono hc ix fun z =>
    cosh_growth S.layer (K.range z).1 (K.range z).2.1 hk ((Control.coarse K F).x_bound z) hg
  have by' := integral_mono hc iy fun z =>
    cosh_growth S.layer (K.range z).1 (K.range z).2.1 hk ((Control.coarse K F).y_bound z) hg
  rw [integral_const, smul_eq_mul, ← load] at bx by'
  change F.outX f = S.testX k + _ at hx
  change F.outY f = S.testY k + _ at hy
  exact ⟨mul_pos hk (sub_pos.mpr hg), by linarith only [bx, hx, hX],
    by linarith only [by', hy, hY]⟩

end Fusion.Transport
