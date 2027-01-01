module

public import FiniteGLR.Radial
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section

set_option autoImplicit false
noncomputable section

open Real MeasureTheory

namespace FiniteGLR.Collar

open Filter Topology Set

def mode (q : ℝ) (u : Field) (m : ℤ) (t : ℝ) : ℂ := coeff q (u t) m

variable {q k L : ℝ} {u : Field} {z : ℂ} {b : Bool}

theorem slice_continuous (hu : Continuous (Function.uncurry u)) (t : ℝ) :
    Continuous (u t) :=
  hu.comp (continuous_const.prodMk continuous_id)

theorem mode_continuous (hu : Continuous (Function.uncurry u)) (q : ℝ) (m : ℤ) :
    Continuous (mode q u m) := by
  let f := fun t θ => wave (-(q + (m : ℝ))) θ * u t θ
  have hc : Continuous (Function.uncurry f) :=
    ((continuous_wave _).comp continuous_snd).mul hu
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 turn)

theorem Section.mode_deriv (hu : Section z u) (q : ℝ) (m : ℤ) (t : ℝ) :
    HasDerivAt (mode q u m) (mode q (radial u) m t) t := by
  let f := fun t θ => wave (-(q + (m : ℝ))) θ * u t θ
  let d := fun t θ => wave (-(q + (m : ℝ))) θ * radial u t θ
  have hc : Continuous (Function.uncurry f) :=
    ((continuous_wave _).comp continuous_snd).mul hu.continuous
  have hd : Continuous (Function.uncurry d) :=
    ((continuous_wave _).comp continuous_snd).mul hu.radialC
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
    (isCompact_uIcc (a := 0) (b := turn))).exists_bound_of_continuousOn hd.continuousOn
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := turn) (F := f) (F' := d) (bound := fun _ => C)
    (Icc_mem_nhds (show t - 1 < t by linarith) (show t < t + 1 by linarith))
    (Eventually.of_forall fun s => (slice_continuous hc s).aestronglyMeasurable)
    ((slice_continuous hc t).intervalIntegrable _ _)
    (slice_continuous hd t).aestronglyMeasurable
    (Eventually.of_forall fun θ hθ s hs => hC (s,θ) ⟨hs,uIoc_subset_uIcc hθ⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ s _ =>
      (((hu.ray θ).differentiable one_ne_zero s).hasDerivAt).const_mul _)
  exact h.2.const_mul _

theorem Section.mode_smooth (hu : Section z u) (q : ℝ) (m : ℤ) :
    ContDiff ℝ 1 (mode q u m) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (hu.mode_deriv q m t).differentiableAt,?_⟩
  rw [show deriv (mode q u m) = mode q (radial u) m from funext fun t => (hu.mode_deriv q m t).deriv]
  exact mode_continuous hu.radialC _ _

def slice (u : Field) (t : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..turn, ‖radial u t θ‖ ^ 2 + ‖angular u t θ‖ ^ 2

theorem Section.continuous_slice (hu : Section z u) : Continuous (slice u) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t θ => ‖radial u t θ‖ ^ 2 + ‖angular u t θ‖ ^ 2)
    (by simpa only [Function.uncurry_def, Pi.pow_def, Pi.add_def] using
        (hu.radialC.norm.pow 2).add (hu.angularC.norm.pow 2)) _ _

theorem Section.density_sum (hu : Section (wave q turn) u) (t : ℝ) :
    HasSum (fun m : ℤ => density (q + m) (mode q u m) t) (turn⁻¹ * slice u t) := by
  have hr := slice_continuous hu.radialC t
  have ha := slice_continuous hu.angularC t
  have he : slice u t = mass (radial u t) + mass (deriv (u t)) :=
    intervalIntegral.integral_add ((hr.norm.pow 2).intervalIntegrable _ _)
      ((ha.norm.pow 2).intervalIntegrable _ _)
  rw [he, mul_add]
  simp only [density, fun m => (hu.mode_deriv q m t).deriv]
  exact (parseval q hr).add (angular_parseval (hu.ring t) (hu.twist t))

theorem Section.normal_lower (hu : Section (wave q turn) u) (hk : 0 ≤ k) (hL : 0 < L)
    (hb : b → ∀ θ, u L θ = 0)
    (h : ∀ m : ℤ, k ≤ |q + m| ∨ coeff q (u 0) m = 0) :
    cost k L b * mass (u 0) ≤ normal L u := by
  let d := fun m : ℤ => density (q + m) (mode q u m)
  have hc (m : ℤ) := density_continuous (q + m) (hu.mode_smooth q m)
  have he (m : ℤ) : cost k L b * ‖coeff q (u 0) m‖ ^ 2 ≤ 4 * ∫ t in (0 : ℝ)..L, d m t := by
    refine radial_lower hk hL (hu.mode_smooth q m) ?_ (h m)
    intro ht
    simp [mode, coeff, hb ht]
  apply (mul_le_mul_iff_right₀ (inv_pos.mpr turn_pos)).mp
  rw [mul_left_comm]
  have hs := (parseval q (hu.ring 0).continuous).mul_left (cost k L b)
  refine le_of_tendsto hs (Eventually.of_forall fun s => ?_)
  refine (Finset.sum_le_sum (s := s) (fun m _ => he m)).trans ?_
  have hi (m : ℤ) (_ : m ∈ s) : IntervalIntegrable (d m) volume 0 L :=
    (hc m).intervalIntegrable _ _
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum hi]
  change _ ≤ turn⁻¹ * (4 * ∫ t in (0 : ℝ)..L, slice u t)
  rw [mul_left_comm turn⁻¹, ← intervalIntegral.integral_const_mul turn⁻¹ (slice u)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine intervalIntegral.integral_mono_on hL.le
    ((continuous_finsetSum s fun m _ => hc m).intervalIntegrable _ _)
    ((continuous_const.mul hu.continuous_slice).intervalIntegrable _ _) ?_
  intro t _
  have ht := hu.density_sum t
  exact (ht.summable.sum_le_tsum s (fun m _ => density_nonneg _ _ _)).trans_eq ht.tsum_eq

theorem Section.projected_lower (hu : Section 1 u) (hL : 0 < L) (hb : b → ∀ θ, u L θ = 0)
    (hm : (∫ θ in (0 : ℝ)..turn, u 0 θ) = 0) :
    cost 1 L b * mass (u 0) ≤ normal L u := by
  have hs : Section (wave 0 turn) u := by simpa using hu
  refine hs.normal_lower zero_le_one hL hb fun m => ?_
  by_cases h : m = 0
  · right
    rw [h, coeff_zero, hm, mul_zero]
  · left
    rw [zero_add]
    have h' : (1 : ℤ) ≤ |m| := by
      have := abs_pos.mpr h
      omega
    exact_mod_cast h'

end FiniteGLR.Collar
end
