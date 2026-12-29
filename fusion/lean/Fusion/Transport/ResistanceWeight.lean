module

public import Fusion.Transport.LabelGate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Gate

open CellTest Filter Topology

variable {S : Cell} {ρ θ t : ℝ}

def weight (S : Cell) (θ ρ t : ℝ) : ℝ :=
  cutoff (S.R * S.Q) ρ t / resistance θ S.R S.Q t

theorem weight_quiet (S : Cell) (θ : ℝ) (hρ : 0 < ρ)
    (ht : |pinch (S.R * S.Q) t| < ρ/4) : weight S θ ρ =ᶠ[𝓝 t] fun _ => 0 := by
  filter_upwards [cutoff_quiet hρ ht] with u hu
  rw [weight, hu, zero_div]

theorem resistance_smooth (S : Cell) (θ : ℝ) (ht : t ≠ 0) :
    ContDiffAt ℝ 2 (resistance θ S.R S.Q) t :=
  (contDiffAt_const.sub (contDiffAt_id.log ht)).add
    ((contDiffAt_const.mul (contDiffAt_const.sub
      ((contDiffAt_id.pow 2).div_const _))).div_const _)

theorem weight_smooth (S : Cell) (hθ : 0 ≤ θ) (hρ : 0 < ρ) :
    ContDiff ℝ 2 (weight S θ ρ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have ha := mul_pos S.span S.depth
  by_cases hx : |pinch (S.R * S.Q) x| < ρ/4
  · exact contDiffAt_const.congr_of_eventuallyEq (weight_quiet S θ hρ hx)
  have he : x ≠ 0 := by
    rintro rfl
    simp [pinch, hρ] at hx
  refine (cutoff_smooth _ _).contDiffAt.div (resistance_smooth S θ he) ?_
  rcases lt_trichotomy |x| (S.R * S.Q) with hl | hl | hl
  · exact (resistance_pos hθ (abs_pos.mpr he) hl).ne'
  · exfalso
    apply hx
    rw [pinch, ← sq_abs x, hl, div_self (sq_pos_of_pos ha).ne', sub_self, mul_zero, abs_zero]
    positivity
  · have hh := log_lt_log ha hl
    rw [log_abs] at hh
    have hn : 1 - x ^ 2 / (S.R * S.Q) ^ 2 ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ (by positivity), one_mul, ← sq_abs x]
      exact pow_le_pow_left₀ ha.le hl.le 2
    exact (add_neg_of_neg_of_nonpos (sub_neg.mpr hh)
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn) (by norm_num))).ne

theorem active (S : Cell) (hθ : 0 ≤ θ) (hρ : 0 < ρ) (ht : |t| ≤ S.R*S.Q)
    (hc : ρ/4 ≤ |pinch (S.R*S.Q) t|) :
    0 < |t| ∧ |t| < S.R*S.Q ∧ ρ ≤ 4 * |t| ∧
    ρ ≤ 8 * |t| * resistance θ S.R S.Q t := by
  have ha := mul_pos S.span S.depth
  have ⟨_,h₂,h₃⟩ := pinch_size ha ht
  have hp := lt_of_lt_of_le (by positivity : 0 < ρ/4) (hc.trans h₃)
  have hl : |t| < S.R * S.Q := by
    by_contra! h
    rw [le_antisymm ht h, sub_self, mul_zero, zero_div] at h₂
    linarith
  have hs := log_le_sub_one_of_pos (div_pos hp ha)
  rw [log_div hp.ne' ha.ne', log_abs] at hs
  have hg : 0 ≤ θ * (S.R ^ 2 + S.Q ^ 2) * (1 - t ^ 2 / (S.R*S.Q)^2) / 2 := by
    have h : 0 ≤ 1 - t ^ 2 / (S.R*S.Q)^2 :=
      sub_nonneg.mpr ((div_le_one (by positivity)).mpr
        (sq_le_sq.mpr (ht.trans (le_abs_self _))))
    positivity
  have he : (S.R * S.Q - |t|) / (S.R * S.Q) ≤ resistance θ S.R S.Q t := by
    rw [sub_div, div_self ha.ne', resistance]
    linarith
  have hb := mul_le_mul_of_nonneg_left he hp.le
  rw [← mul_div_assoc] at hb
  exact ⟨hp, hl, by linarith, by linarith⟩

private theorem span_first (S : Cell) (θ : ℝ) (ht : t ≠ 0) :
    deriv (resistance θ S.R S.Q) t = -t⁻¹ - θ * S.diameterSq * t / (S.R * S.Q)^2 := by
  have hd := (((((hasDerivAt_id' t).fun_pow 2).div_const ((S.R*S.Q)^2)).const_sub 1
    ).const_mul (θ * (S.R^2 + S.Q^2))).div_const 2
  refine (((hasDerivAt_log ht).const_sub (log (S.R*S.Q))).add hd).deriv.trans ?_
  unfold Cell.diameterSq
  push_cast
  ring

private theorem span_second (S : Cell) (θ : ℝ) (ht : t ≠ 0) :
    deriv (deriv (resistance θ S.R S.Q)) t = (t^2)⁻¹ - θ * S.diameterSq / (S.R * S.Q)^2 := by
  have he : deriv (resistance θ S.R S.Q) =ᶠ[𝓝 t]
      fun u => -u⁻¹ - θ * S.diameterSq * u / (S.R * S.Q)^2 := by
    filter_upwards [eventually_ne_nhds ht] with u hu
    exact span_first S θ hu
  rw [he.deriv_eq]
  have hd := ((hasDerivAt_id' t).const_mul (θ * S.diameterSq)).div_const ((S.R*S.Q)^2)
  exact ((hasDerivAt_inv ht).neg.sub hd).deriv.trans (by ring)

theorem span_rates (S : Cell) (hθ : 0 ≤ θ) (ht : t ≠ 0) (hh : |t| ≤ S.R*S.Q) :
    |t| * |deriv (resistance θ S.R S.Q) t| ≤ S.factor θ ∧
    |t| ^ 2 * |deriv (deriv (resistance θ S.R S.Q)) t| ≤ S.factor θ := by
  have ha := mul_pos S.span S.depth
  have hp : 0 ≤ S.diameterSq := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have he : θ * S.diameterSq * (t^2 / (S.R*S.Q)^2) ≤ θ * S.diameterSq :=
    mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr
      (sq_le_sq.mpr (hh.trans (le_abs_self _))))
  have hb : 0 ≤ θ * S.diameterSq * (t^2 / (S.R*S.Q)^2) := by positivity
  have h₁ : t * deriv (resistance θ S.R S.Q) t =
      -1 - θ * S.diameterSq * (t^2 / (S.R*S.Q)^2) := by
    rw [span_first S θ ht]
    field_simp
  have h₂ : t^2 * deriv (deriv (resistance θ S.R S.Q)) t =
      1 - θ * S.diameterSq * (t^2 / (S.R*S.Q)^2) := by
    rw [span_second S θ ht]
    field_simp
  rw [← abs_mul, ← abs_pow, ← abs_mul, h₁, h₂, Cell.factor, abs_le, abs_le]
  constructor <;> constructor <;> linarith

theorem weight_identity (S : Cell) (hθ : 0 ≤ θ) (hρ : 0 < ρ) (ht : 0 < |t|)
    (hh : |t| < S.R*S.Q) :
    let w := weight S θ ρ
    let L := resistance θ S.R S.Q
    let c := cutoff (S.R*S.Q) ρ
    w t * L t = c t ∧
    deriv w t * L t + w t * deriv L t = deriv c t ∧
    deriv (deriv w) t * L t + 2 * deriv w t * deriv L t +
      w t * deriv (deriv L) t = deriv (deriv c) t := by
  intro w L c
  have hn := abs_pos.mp ht
  have he : w * L =ᶠ[𝓝 t] c := by
    filter_upwards [((resistance_smooth S θ hn).continuousAt.eventually
      (eventually_ne_nhds (resistance_pos hθ ht hh).ne'))] with u hu
    exact div_mul_cancel₀ _ hu
  have hw : ContDiff ℝ 2 w := weight_smooth S hθ hρ
  have hl : ContDiffAt ℝ 2 L t := resistance_smooth S θ hn
  have h₁ : deriv c =ᶠ[𝓝 t] fun u => deriv w u * L u + w u * deriv L u := by
    apply he.deriv.symm.trans
    filter_upwards [eventually_ne_nhds hn] with u hu
    exact deriv_mul (hw.differentiable (by decide) u)
      ((resistance_smooth S θ hu).differentiableAt (by decide))
  have hdw := (hw.differentiable (by decide) t).hasDerivAt
  have hdl := (hl.differentiableAt (by decide)).hasDerivAt
  have hww := ((deriv_smooth hw).differentiable one_ne_zero t).hasDerivAt
  have hll := ((hl.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  refine ⟨he.eq_of_nhds, h₁.eq_of_nhds.symm, ?_⟩
  rw [h₁.deriv_eq]
  exact (((hww.mul hdl).add (hdw.mul hll)).deriv.trans (by ring)).symm

end Gate

end Fusion.Transport
