module

public import Fusion.Transport.ModeIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Angular

open Island CellTest Geometry Filter Topology Set

variable {B : FlightBox} {S : Cell} {F G : Flux S}
    {k θ β ω ω₁ ω₂ p P t z x a b r w M C m₀ κ δ d c ν ζ : ℝ}

def taper (s : ℝ) := ∫ u in (0:ℝ)..1, (1-u)*cos (u*s)

theorem taper_cont : Continuous taper :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (show Continuous (Function.uncurry fun s u : ℝ => (1-u)*cos (u*s)) by
      unfold Function.uncurry; fun_prop) 0 1

theorem taper_close (hx : |x| ≤ 1) : 1/4 ≤ taper x := by
  have hc : Continuous fun u : ℝ => (1-u)*cos (u*x) := by fun_prop
  have hd : Continuous fun u : ℝ => (1-u)/2 := by fun_prop
  have ht : (∫ u in (0:ℝ)..1, (1-u)/2) = 1/4 := by
    rw [intervalIntegral.integral_div,intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _),intervalIntegral.integral_const,
      integral_id]
    norm_num
  rw [← ht]
  apply intervalIntegral.integral_mono_on zero_le_one (hd.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)
  intro u hu
  have hs : |u*x| ≤ 1 := by rw [abs_mul,abs_of_nonneg hu.1]; exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans hx
  have hq : (u*x)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hs 2
  have ho : 1/2 ≤ cos (u*x) := by linarith [Real.one_sub_sq_div_two_le_cos (x := u*x)]
  simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left ho (sub_nonneg.mpr hu.2)

theorem taper_pos (x : ℝ) : 0 ≤ taper x := by
  by_cases hx : x = 0
  · exact (by norm_num : (0:ℝ) ≤ 1/4).trans (taper_close (by simp [hx]))
  let f (u : ℝ) := (1-u)*sin (u*x)/x-cos (u*x)/x^2
  have hd (u : ℝ) : HasDerivAt f ((1-u)*cos (u*x)) u := by
    have hu := (hasDerivAt_id' u).mul_const x
    convert ((((hasDerivAt_id' u).const_sub 1).mul hu.sin).div_const x).sub
      (hu.cos.div_const (x^2)) using 1
    field_simp
    ring
  have hc : Continuous fun u : ℝ => (1-u)*cos (u*x) := by fun_prop
  rw [taper,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hc.intervalIntegrable _ _)]
  simpa [f,sub_eq_add_neg,add_comm,div_eq_mul_inv] using
    sub_nonneg.mpr (div_le_div_of_nonneg_right (cos_le_one x) (sq_nonneg x))


def kernelMean (B : FlightBox) (S : Cell) (k z P x : ℝ) :=
  extent B 1 (pose S k) x*taper (P*(sampleLabel S k x-sampleLabel S k z))

theorem kernelMean_cont (B : FlightBox) (S : Cell) (k z P : ℝ) :
    Continuous (kernelMean B S k z P) :=
  (extent_reg _ _ _).continuous.mul
    (taper_cont.comp (continuous_const.mul
      ((label_smooth _ _).continuous.sub continuous_const)))

def spectrum (B : FlightBox) (S : Cell) (k z P u : ℝ) :=
  (1-u)*coefficient B S k z (P*u)

theorem spectrum_mean (B : FlightBox) (S : Cell) (k z P : ℝ) :
    Continuous (spectrum B S k z P) ∧
    (∫ u in (0:ℝ)..1, spectrum B S k z P u) = S.incident (kernelMean B S k z P) := by
  let f (u x : ℝ) := (1-u)*(extent B 1 (pose S k) x*
    cos (P*u*(sampleLabel S k x-sampleLabel S k z)))
  have he : spectrum B S k z P = fun u => S.incident (f u) := by
    ext u
    rw [spectrum,coefficient,← Cell.incident_scale]
  have hc : Continuous (Function.uncurry f) := by
    have hh := (extent_reg B 1 (pose S k)).continuous
    have hl := (label_smooth S k).continuous
    unfold Function.uncurry f
    fun_prop
  rw [he]
  refine ⟨incident_family S hc,?_⟩
  rw [incident_exchange S hc zero_le_one]
  refine congrArg S.incident (funext fun x => ?_)
  rw [kernelMean,taper,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  unfold f
  rw [← mul_assoc u P,mul_comm u P,mul_left_comm (1-u)]

def density (B : FlightBox) (S : Cell) (k z P v : ℝ) :=
  spectrum B S k z P (v^2)*(2*v)

theorem density_mean (B : FlightBox) (S : Cell) (k z P : ℝ) :
    Continuous (density B S k z P) ∧
    (∫ v in (0:ℝ)..1, density B S k z P v) = S.incident (kernelMean B S k z P) := by
  obtain ⟨hc,he⟩ := spectrum_mean B S k z P
  refine ⟨(hc.comp (continuous_id.pow 2)).mul (continuous_const.mul continuous_id),?_⟩
  have hd (v : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*v) v := by
    simpa using hasDerivAt_pow 2 v
  have hs := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1) (fun v _ => hd v)
    (show Continuous (fun v : ℝ => 2*v) by fun_prop).continuousOn hc
  rw [zero_pow (by decide : 2 ≠ 0),one_pow] at hs
  exact hs.trans he

end Angular

end Fusion.Transport
