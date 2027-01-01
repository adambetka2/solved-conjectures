module

public import Fusion.Transport.PowerBalance

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

open Fusion.Geometry

variable {S : Cell} {K : Coefficients S} {F : Flux S} {g : ℝ}

theorem Cell.floor_pos (S : Cell) (hg : 0 < g) : 0 < S.floorWeight g :=
  sub_pos.mpr (penalty_lt_one hg)

theorem normalized_model (S : Cell) (hg : 0 < g) (vx vy : Rect S → ℝ)
    (V : ℝ) (hv : 0 ≤ V) (hb : ∀ z, |vx z| ≤ V ∧ |vy z| ≤ V) :
    ∃ K : Coefficients S, K.normalized g ∧ K.driftX = vx ∧ K.driftY = vy ∧ K.V = V ∧
      K.δ = penalty g S.R S.Q ∧ K.χ = peakVariation g S.R S.Q := by
  have hh : 0 ≤ peakVariation g S.R S.Q := by
    unfold peakVariation
    positivity
  refine ⟨⟨fun z => weight g z.1 z.2, fun z => variation g z.1 z.2, vx, vy,
    penalty g S.R S.Q, peakVariation g S.R S.Q, V,
    ⟨penalty_nonneg hg, penalty_lt_one hg⟩, hh, hv, ?_⟩,
    fun _ => ⟨rfl,rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  intro z
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  have hw := metric_bounds hg hx hy
  exact ⟨hw.1, hw.2.1, variation_upper hg hx hy, hb z⟩

private theorem variation_loss (hg : 0 < g) (x y : ℝ) :
    |variation g x y| ≤ 2 * weight g x y * (1 - weight g x y) := by
  have hp : 0 < g ^ 2 + x ^ 2 + y ^ 2 := by positivity
  have hw : 0 < weight g x y := by unfold weight; positivity
  rw [variation, abs_div, abs_of_pos hp, abs_mul, abs_mul, abs_neg, abs_of_pos hw,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), metric_loss hg, penalty, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ⟨by nlinarith [sq_nonneg y],
      by nlinarith [sq_nonneg x]⟩) (by positivity)) hp.le

theorem exposure_integrable (F : Flux S) (hg : 0 < g) :
    Integrable (fun z : Rect S => 1 - weight g z.1 z.2) (F.heat : Measure (Rect S)) := by
  have hc : Continuous (fun z : Rect S => 1 - weight g z.1 z.2) := by
    unfold weight
    refine continuous_const.sub (continuous_const.div ?_ ?_)
    · exact (continuous_const.add (continuous_fst.subtypeVal.pow 2)).add
        (continuous_snd.subtypeVal.pow 2)
    · intro z
      positivity
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def Control.localLoss (F : Flux S) (hg : 0 < g) (hn : K.normalized g) : Control K F where
  loss z := 1 - weight g z.1 z.2
  rate z := 3 * (1 - weight g z.1 z.2) + K.V / S.a
  loss_int := exposure_integrable F hg
  rate_int := ((exposure_integrable F hg).const_mul 3).add (integrable_const _)
  attenuation z := by rw [(hn z).1]
  drift z := by
    rw [(hn z).1, (hn z).2, metric_loss hg]
    have hm := metric_bounds hg (le_refl |z.1.val|) (le_refl |z.2.val|)
    have hh := variation_loss hg z.1 z.2
    rw [metric_loss hg] at hh
    have hu := mul_le_mul_of_nonneg_right hm.2.1
      (penalty_nonneg (R := z.1.val) (Q := z.2.val) hg)
    linarith

theorem Control.local_rate (F : Flux S) (hg : 0 < g) (hn : K.normalized g) :
    (Control.localLoss F hg hn).totalRate = F.charge g K.V := by
  have hi := exposure_integrable F hg
  unfold Control.totalRate Control.localLoss Flux.charge Flux.exposure
  dsimp only
  rw [integral_add (hi.const_mul 3) (integrable_const _), integral_const_mul, integral_const,
    smul_eq_mul, load, mul_comm _ (K.V / S.a)]

theorem drift_pair {x v R V : ℝ} (hx : |x| ≤ R) (hv : |v| ≤ V) :
    -(R * V) ≤ x * v := by
  apply (abs_le.mp _).1
  rw [abs_mul]
  exact mul_le_mul hx hv (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem radial_metric (hg : 0 < g) (x y : ℝ) :
    weight g x y * (x ^ 2 + y ^ 2) = g ^ 2 * (1 - weight g x y) := by
  rw [metric_loss hg, weight, penalty]
  ring

private theorem radial_floor (S : Cell) (hg : 0 < g) {x y : ℝ}
    (hx : |x| ≤ S.R) (hy : |y| ≤ S.Q) :
    4 * g ^ 2 * S.floorWeight g * (1 - weight g x y) ≤
      4 * weight g x y * (x ^ 2 + y ^ 2) + 2 * variation g x y * (x ^ 2 - y ^ 2) := by
  have hw := metric_bounds hg hx hy
  have hh := abs_le.mp (variation_loss hg x y)
  have ht := mul_le_mul_of_nonneg_right hh.1 (sq_nonneg x)
  have hu := mul_le_mul_of_nonneg_right hh.2 (sq_nonneg y)
  have hb : S.floorWeight g ≤ weight g x y := hw.1
  have hk := mul_le_mul_of_nonneg_right hb
    (mul_nonneg (sq_nonneg g) (sub_nonneg.mpr hw.2.1))
  have hr := congrArg (weight g x y * ·) (radial_metric hg x y)
  linarith only [hk, hr, ht, hu]

theorem local_dissipation (hg : 0 < g) (hn : K.normalized g) (z : Rect S) :
    4 * g ^ 2 * S.floorWeight g * (1 - weight g z.1 z.2) +
      (4 * S.a ^ 2 - 2 * (S.R + S.Q) * K.V) ≤
      K.applyX (fun t => t ^ 2) z + K.applyY (fun t => t ^ 2) z := by
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  have h₁ := drift_pair hx (K.range z).2.2.2.1
  have h₂ := drift_pair hy (K.range z).2.2.2.2
  rw [Coefficients.applyX, Coefficients.applyY, projected_raw, projected_raw,
    (hn z).1, (hn z).2]
  linarith only [h₁, h₂, radial_floor S hg hx hy]

theorem Flux.radial_transfer (hs : F.steady K) {d : Rect S → ℝ} {A B : ℝ}
    (hd : Integrable d (F.heat : Measure (Rect S)))
    (h : ∀ z, A * d z + B ≤ K.applyX (fun t => t ^ 2) z + K.applyY (fun t => t ^ 2) z) :
    A * (∫ z, d z ∂(F.heat : Measure (Rect S))) + B * load F.heat ≤
      S.diameterSq - S.rawX - S.rawY := by
  let f (t : ℝ) := t ^ 2
  have hf : ContDiff ℝ 2 f := contDiff_id.pow 2
  have hu (r t : ℝ) (ht : |t| ≤ r) : f t ≤ r ^ 2 :=
    sq_le_sq.mpr (ht.trans (le_abs_self _))
  have hX := (Flux.outX_bound (f := f) (C := S.R ^ 2) hs rfl
    (neg_sq S.R) (fun _ => sq_nonneg _) (hu S.R)).2
  have hY := (Flux.outY_bound (f := f) (C := S.Q ^ 2) hs rfl
    (neg_sq S.Q) (fun _ => sq_nonneg _) (hu S.Q)).2
  have ⟨ix, hx⟩ := Flux.steady_x hs hf
  have ⟨iy, hy⟩ := Flux.steady_y hs hf
  have hi := hd.const_mul A
  have hm := integral_mono (hi.add (integrable_const B)) (ix.add iy) h
  change (∫ z, A * d z + B ∂(F.heat : Measure (Rect S))) ≤
    ∫ z, K.applyX f z + K.applyY f z ∂(F.heat : Measure (Rect S)) at hm
  rw [integral_add hi (integrable_const B), integral_add ix iy, integral_const_mul, integral_const,
    smul_eq_mul, ← load] at hm
  change A * (∫ z, d z ∂(F.heat : Measure (Rect S))) + load F.heat * B ≤ _ at hm
  change F.outX f = S.rawX + _ at hx
  change F.outY f = S.rawY + _ at hy
  change A * (∫ z, d z ∂(F.heat : Measure (Rect S))) + B * load F.heat ≤ S.R ^ 2 + S.Q ^ 2 - S.rawX - S.rawY
  linarith only [hm, hx, hy, hX, hY]

theorem Flux.radial_budget (hg : 0 < g) (hn : K.normalized g) (hs : F.steady K) :
    4 * g ^ 2 * S.floorWeight g * F.exposure g +
      (4 * S.a ^ 2 - 2 * (S.R + S.Q) * K.V) * load F.heat ≤ S.diameterSq - S.rawX - S.rawY := by
  exact Flux.radial_transfer hs (exposure_integrable F hg) (local_dissipation hg hn)

theorem Flux.exposure_nonneg (F : Flux S) (hg : 0 < g) : 0 ≤ F.exposure g := by
  refine integral_nonneg fun z => ?_
  rw [metric_loss hg]
  exact penalty_nonneg hg

theorem Flux.bounded_exposure (hg : 0 < g) (hn : K.normalized g) (hs : F.steady K)
    (hv : K.V = 0) : F.exposure g ≤ S.ceiling g := by
  have hb := Flux.radial_budget hg hn hs
  rw [hv, mul_zero, sub_zero] at hb
  have hx : 0 ≤ S.rawX := S.incident_nonneg fun _ => sq_nonneg _
  have hy : 0 ≤ S.rawY := S.incident_nonneg fun _ => sq_nonneg _
  have hp := S.floor_pos hg
  rw [Cell.ceiling, le_div_iff₀ (by positivity)]
  have hh := mul_nonneg (by positivity : 0 ≤ 4 * S.a ^ 2) (load_nonneg F.heat)
  linarith

theorem Flux.normalized_bounds (hg : 0 < g) (hn : K.normalized g) (hs : F.steady K) :
    F.records (F.charge g K.V / S.N) ∧ F.captures (F.momentCost g K.V) ∧
    2 * load F.heat ≤ S.N ^ 2 - S.momentX + 2 * (F.exposure g + S.N * F.charge g K.V) ∧
    2 * load F.heat ≤ S.M ^ 2 - S.momentY + 2 * (F.exposure g + S.M * F.charge g K.V) := by
  have hc := (Control.localLoss F hg hn).certificate hs
  have hm := (Control.localLoss F hg hn).moments hs
  rw [Control.local_rate] at hc hm
  exact ⟨hc, hm⟩

theorem Flux.records_mono {e u : ℝ} (h : F.records e) (heu : e ≤ u) : F.records u := by
  obtain ⟨c, hp, hn, hq, hd, he⟩ := h
  have hb := c.error.trans (add_le_add_right (he.le.trans heu) _)
  exact ⟨⟨c.plus, c.minus, c.escape, c.D, u, c.plus_nonneg, c.minus_nonneg, c.escape_nonneg,
    c.defect_nonneg.trans (he.le.trans heu), c.balance, hb⟩, hp, hn, hq, hd, rfl⟩

theorem Flux.captures_mono {e u : ℝ} (h : F.captures e) (heu : e ≤ u) : F.captures u :=
  ⟨h.1.trans (add_le_add_right heu _), h.2.trans (add_le_add_right heu _)⟩

theorem Flux.uniform_of_steady (hg : 0 < g) (hn : K.normalized g) (hs : F.steady K)
    (hv : K.V = 0) : F.uniform g := by
  obtain ⟨hc, hm, _⟩ := Flux.normalized_bounds hg hn hs
  have hb := Flux.bounded_exposure hg hn hs hv
  have he : F.charge g K.V = 3 * F.exposure g := by simp [charge, hv]
  refine ⟨hb, Flux.records_mono hc ?_, Flux.captures_mono hm ?_⟩
  · rw [he, Cell.uniformDefect]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) S.N_pos.le
  · rw [Flux.momentCost, he, Cell.uniformBudget]
    have h := mul_le_mul_of_nonneg_left hb (add_pos S.N_pos S.M_pos).le
    linarith

theorem exposure_bounds : ExposureTarget := by
  intro S g hg
  refine ⟨normalized_model S hg, fun K F hn hs => ?_⟩
  obtain ⟨h, c, x, y⟩ := Flux.normalized_bounds hg hn hs
  exact ⟨F.exposure_nonneg hg, Flux.radial_budget hg hn hs, h, c, x, y,
    Flux.uniform_of_steady hg hn hs⟩

end Fusion.Transport
