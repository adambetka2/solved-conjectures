module

public import Fusion.Geometry.PhaseInverse

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry

open Real Set

theorem bow_cap {k x t : ℝ} (hk : 0 < k) (hx : |x| ≤ t) :
    |bow k x| ≤ (t - wave k t) / 2 := by
  have hm : Monotone (fun z => z - wave k z) := by
    intro a b h
    have hl := (le_abs_self _).trans (abs_sin_sub_sin_le (2*k*b) (2*k*a))
    have hp : 0 < 2 * k := by positivity
    rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left h hp.le))] at hl
    have hr : wave k b - wave k a ≤ b - a := by
      rw [wave,wave,← sub_div,div_le_iff₀ hp]
      linarith
    linarith
  have hu := hm (abs_le.mp hx).2
  have hl := hm (abs_le.mp hx).1
  simp only [wave_odd] at hl
  unfold bow
  exact abs_le.mpr ⟨by linarith, by linarith⟩

namespace Section

variable {S : Section} {J : Access} {k A Z e E : ℝ}

theorem tilt_record (S : Section) (k A Z : ℝ) :
    S.M * S.L + √(1 + S.M ^ 2) * S.rotated k A Z =
      S.demand S.M A Z + bow k (phase S.M A Z) := by
  have hd : 0 < √(1 + S.M ^ 2) := by positivity
  let B := Magnet.mk k S.M A Z 0
  change S.M * S.L + √(1 + S.M ^ 2) * ((B.U 0 0 + S.M * B.V 0 0) / √(1 + S.M ^ 2)) = _
  rw [mul_div_cancel₀ _ hd.ne', (B.field_raw 0 0).1, B.sum_raw]
  simp only [Magnet.X₀, coordinate, B, spanPhase, mul_zero,add_zero,zero_add,sub_zero,demand]
  ring

theorem rotate_error (hc : S.calibrated J k) (hs : S.state S.M A Z) (he : |e| ≤ J.total) :
    |S.demand S.M A Z - (S.M * S.L + √(1 + S.M ^ 2) * (S.rotated k A Z + e))| ≤
      S.turnedError J k := by
  rw [mul_add, ← add_assoc, tilt_record, sub_add_eq_sub_sub, sub_add_cancel_left]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg,abs_mul,abs_of_nonneg (sqrt_nonneg _),turnedError,add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left he (sqrt_nonneg _))
    (bow_cap hc.1 (phase_range hs))

theorem stroke_error {v : ℝ} (hi : 0 ≤ S.stroke E)
    (hs : S.state S.M A Z) (he : |S.demand S.M A Z - v| ≤ E) :
    |S.demand S.M A Z - trim (S.stroke E) v| ≤ E := by
  have hd := demand_le (m := S.M) hs.2.1 hs.2.2
  rw [abs_of_nonneg S.nonneg] at hd
  refine trim_margin hi ?_ he
  rwa [stroke, sub_add_cancel]

theorem rotated_solution (hc : S.calibrated J k) :
    0 ≤ S.turnedError J k ∧
    S.turnedError J k ≤ √(1 + S.M ^ 2) * J.total + k ^ 2 * S.phaseCap ^ 3 / 3 ∧
    (S.stroke (S.turnedError J k) ∈ Icc 0 S.I →
      (∀ v, |S.turnedCommand J k v| ≤ S.stroke (S.turnedError J k)) ∧
        ∀ A Z e : ℝ, S.state S.M A Z → |e| ≤ J.total →
          |S.demand S.M A Z - S.turnedCommand J k (S.rotated k A Z + e)| ≤ S.turnedError J k) := by
  have hh := wave_loss hc.1 S.phase_nonneg
  have hn := add_nonneg J.shared J.localNoise
  refine ⟨add_nonneg (mul_nonneg (sqrt_nonneg _) hn) (div_nonneg hh.1 (by norm_num)), ?_, ?_⟩
  · rw [turnedError]
    linarith only [hh.2]
  · intro hi
    exact ⟨fun _ => trim_range hi.1 _,fun _ _ _ hs he =>
      stroke_error hi.1 hs (rotate_error hc hs he)⟩

end Section

end Fusion.Geometry
