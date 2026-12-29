module

public import Fusion.Transport.SourceOrder

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

variable {S : Cell} {K : Coefficients S} {θ R Q x y t ρ g : ℝ}

theorem Coefficients.guide_of_normalized (hg : 0 < g) (hn : K.normalized g) :
    K.guided (1 / g ^ 2) := by
  intro z
  rw [(hn z).1, (hn z).2]
  unfold Geometry.variation Geometry.weight
  constructor <;> field_simp
  ring

theorem Cell.factor_one (S : Cell) (hθ : 0 ≤ θ) : 1 ≤ S.factor θ :=
  le_add_of_nonneg_right (mul_nonneg hθ (add_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem lowLabel_cont (ρ : ℝ) : Continuous (lowLabel ρ) :=
  continuous_const.max (continuous_const.min
    (continuous_const.sub (continuous_id.abs.div_const ρ)))

theorem lowLabel_range (ρ t : ℝ) : 0 ≤ lowLabel ρ t ∧ lowLabel ρ t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem lowLabel_full (hρ : 0 < ρ) (ht : |t| ≤ ρ) : lowLabel ρ t = 1 := by
  have he := (div_le_one hρ).mpr ht
  rw [lowLabel, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem lowLabel_zero (hρ : 0 < ρ) (ht : 2 * ρ ≤ |t|) : lowLabel ρ t = 0 := by
  rw [lowLabel, max_eq_left (min_le_of_right_le (sub_nonpos.mpr ((le_div_iff₀ hρ).mpr ht)))]

theorem Cell.corner_zero (S : Cell) (hρ : 0 < ρ)
    (h : (|S.d| + S.w + S.b) * (|S.c| + |S.m| * (S.w + S.b)) + 2 * ρ ≤ S.R * S.Q) :
    S.cornerMass ρ = 0 := by
  have hc : Continuous (fun x => lowLabel ρ (S.R * S.Q - |x * S.sourceY x|)) :=
    (lowLabel_cont ρ).comp (continuous_const.sub (continuous_id.mul S.source_continuous).abs)
  refine (S.incident_congr hc (continuous_const (y := 0)) ?_).trans (S.incident_const 0)
  intro x hx
  obtain ⟨hp, hq⟩ := S.source_bounds hx
  have he := mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)
  rw [← abs_mul] at he
  exact lowLabel_zero hρ ((by linarith : 2 * ρ ≤ S.R * S.Q - |x * S.sourceY x|).trans
    (le_abs_self _))

theorem label_span (hx : |x| ≤ R) (hy : |y| ≤ Q) : |x * y| ≤ R * Q := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem crossing_nonneg (hθ : 0 ≤ θ) (hq : 0 < Q) (hy : |y| ≤ Q) (hy' : y ≠ 0)
    (x : ℝ) : 0 ≤ crossing θ Q x y := by
  have ht := log_le_log (abs_pos.mpr hy') hy
  rw [log_abs] at ht
  have he : 0 ≤ 1 - y ^ 2 / Q ^ 2 :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (sq_le_sq.mpr (hy.trans (le_abs_self _))))
  exact add_nonneg (sub_nonneg.mpr ht) (by positivity)

theorem resistance_split (θ : ℝ) (hr : 0 < R) (hq : 0 < Q) (hx : x ≠ 0) (hy : y ≠ 0) :
    resistance θ R Q (x * y) = crossing θ Q x y + crossing θ R y x := by
  rw [resistance, log_mul hr.ne' hq.ne', log_mul hx hy]
  unfold crossing
  field_simp
  ring

theorem resistance_pos (hθ : 0 ≤ θ) (hp : 0 < |t|) (ht : |t| < R * Q) :
    0 < resistance θ R Q t := by
  have hl := log_lt_log hp ht
  rw [log_abs] at hl
  have ha : 0 < R * Q := hp.trans ht
  have he : 0 ≤ 1 - t ^ 2 / (R * Q) ^ 2 :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (sq_le_sq.mpr (ht.le.trans (le_abs_self _))))
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr hl) (by positivity)

theorem crossing_range (hθ : 0 ≤ θ) (hr : 0 < R) (hq : 0 < Q) (hx : |x| ≤ R)
    (hy : |y| ≤ Q) (hp : 0 < |x * y|) :
    0 ≤ crossing θ Q x y ∧ crossing θ Q x y ≤ resistance θ R Q (x*y) := by
  obtain ⟨hx',hy'⟩ := mul_ne_zero_iff.mp (abs_pos.mp hp)
  rw [resistance_split _ hr hq hx' hy']
  exact ⟨crossing_nonneg hθ hq hy hy' _, le_add_of_nonneg_right
    (crossing_nonneg hθ hr hx hx' _)⟩

theorem share_range (hθ : 0 ≤ θ) (hr : 0 < R) (hq : 0 < Q) (σ : ℝ) (hx : |x| ≤ R)
    (hy : |y| ≤ Q) : 0 ≤ share θ R Q σ x y ∧ share θ R Q σ x y ≤ 1 := by
  unfold share
  split
  · next h =>
      have hL := resistance_pos hθ h.1 h.2.1
      have hb := crossing_range hθ hr hq hx hy h.1
      exact ⟨div_nonneg hb.1 hL.le, (div_le_one hL).mpr hb.2⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem Cell.reference_measurable (S : Cell) (θ σ : ℝ) :
    Measurable fun x => share θ S.R S.Q σ x (S.sourceY x) := by
  have hm := S.source_continuous.measurable
  unfold share crossing resistance
  have hs : MeasurableSet {x : ℝ | σ = 0 ∨ 0 < σ * x} := by
    by_cases hz : σ = 0
    · simp [hz]
    · simp only [hz, false_or]
      exact measurableSet_lt measurable_const (measurable_const.mul measurable_id)
  have ht : Measurable (fun x => |x * S.sourceY x|) :=
    (continuous_id.mul S.source_continuous).abs.measurable
  apply Measurable.ite ((measurableSet_lt measurable_const ht).inter
    ((measurableSet_lt ht measurable_const).inter hs)) _ measurable_const
  measurability

theorem Cell.reference_range (S : Cell) (hθ : 0 ≤ θ) (σ : ℝ) :
    0 ≤ S.reference θ σ ∧ S.reference θ σ ≤ 1 := by
  have hm := S.reference_measurable θ σ
  have hh := S.incident_order hm hm fun _ hx =>
    let h := share_range hθ S.span S.depth σ (S.in_cell hx).1 (S.in_cell hx).2
    ⟨h.1, le_rfl, h.2⟩
  exact ⟨hh.1, hh.2.2⟩

end Fusion.Transport
