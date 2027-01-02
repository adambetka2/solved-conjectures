module

public import WeakMitter.Rank
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators

namespace WeakMitter

variable {n m : ℕ}


open MeasureTheory Set

theorem scale_joint (s : Block n) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun u : Point n × ℝ => scale s u.2 u.1) := by
  simp_rw [scale_eq]
  exact ((part_smooth sᶜ).comp contDiff_fst).add
    (contDiff_snd.smul ((part_smooth s).comp contDiff_fst))

namespace Model

variable (S : Model n m) (s : Block n)

def integrand (x : Point n) (t : ℝ) : ℝ := dot s x (S.f (scale s t x))

def gauge (x : Point n) : ℝ := ∫ t in (0 : ℝ)..1, S.integrand s x t

theorem integrand_smooth :
    ContDiff ℝ (∞ : WithTop ℕ∞) (Function.uncurry (S.integrand s)) := by
  unfold Function.uncurry integrand dot
  exact ContDiff.sum fun i _ => ((contDiff_coord i).comp contDiff_fst).mul
    (((contDiff_pi.mp S.hf) i).comp (scale_joint s))

theorem gauge_smooth : Smooth (S.gauge s) := by
  have H := ContDiff.parametric_integral (μ := volume) (k := Icc (0 : ℝ) 1)
    (s₀ := Ioc (0 : ℝ) 1) isCompact_Icc Ioc_subset_Icc_self
    (measure_Ioc_lt_top.ne) (S.integrand_smooth s)
  unfold gauge
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact H

theorem gauge_scale (x : Point n) (t : ℝ) :
    S.gauge s (scale s t x) = ∫ u in (0 : ℝ)..t, S.integrand s x u := by
  have h : S.integrand s (scale s t x) = fun u => t * S.integrand s x (u*t) := by
    funext u
    unfold integrand dot
    rw [scale_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [show scale s t x i = t * x i from ite_eq_left hi]; ring
  unfold gauge
  rw [h, intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_right (S.integrand s x), zero_mul, one_mul]

theorem gauge_radial (x : Point n) : radialDeriv s (S.gauge s) x = dot s x (S.f x) := by
  have hc : Continuous (S.integrand s x) := by
    have H := (S.integrand_smooth s).continuous.comp
      ((continuous_const (y := x)).prodMk (continuous_id (X := ℝ)))
    exact H
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (0 : ℝ) 1) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hh := scale_derivative s (S.gauge_smooth s) x 1
  simp_rw [S.gauge_scale] at hh
  have he := hh.unique hd
  rw [scale_one, integrand, scale_one] at he
  rw [radialDeriv_eq]
  exact he

def positive : SmoothFn n := ⟨fun x => Real.exp (S.gauge s x),
  mem_smoothFn.mpr (S.gauge_smooth s).exp⟩

theorem positive_ne (x : Point n) : (S.positive s).val x ≠ 0 := (Real.exp_pos _).ne'

theorem positive_deriv (i : Fin n) (x : Point n) :
    partialDeriv i (S.positive s).val x =
      (S.positive s).val x * partialDeriv i (S.gauge s) x :=
  partialDeriv_comp_exp _ (S.gauge_smooth s) _

theorem positive_radial (x : Point n) :
    radialDeriv s (S.positive s).val x = (S.positive s).val x * dot s x (S.f x) := by
  rw [← S.gauge_radial]
  simp only [radialDeriv, positive_deriv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Model

namespace Dilation

variable {S : Model n m} {s : Block n} (R : Dilation S s)

theorem H_action (φ : SmoothFn n) (x : Point n) :
    (R.H.val φ).val x =
      radialDeriv s φ.val x + ((1 / 2 : ℝ) * s.card - dot s x (S.f x)) * φ.val x := by
  change (⁅S.L, R.e.val⁆ φ).val x = _
  rw [R.radial, bracket_zakai_mulOp, quad_laplacian]
  have h : ∑ i, S.f x i * partialDeriv i (quad s) x = dot s x (S.f x) := by
    simp only [deriv_quad, mul_comm (S.f x _)]
    exact dot_part _ _ _
  rw [h]
  exact congrArg (fun w => w + _) (congrFun (quad_radial s φ.val) x)

theorem H_positive : R.H.val (S.positive s) = ((1 / 2 : ℝ) * s.card) • S.positive s := by
  ext x
  rw [R.H_action, S.positive_radial]
  change _ = 1/2 * (s.card : ℝ) * (S.positive s).val x
  ring

end Dilation

end WeakMitter
