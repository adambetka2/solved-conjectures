module

public import Fusion.Transport.GuideBound

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Axis

open Gate CellTest LabelTest

variable {S : Cell} {K : Coefficients S} {F : Flux S} {A t ρ θ Θ : ℝ}

def side (A ρ v t : ℝ) : ℝ := step (2-(A+v*t)/(2*ρ))

def cap (A ρ t : ℝ) : ℝ := side A ρ 1 t + side A ρ (-1) t

def corners (S : Cell) (ρ : ℝ) : Test := fun z => cap (S.R*S.Q) ρ (z.1*z.2)

theorem side_smooth (A ρ v : ℝ) : ContDiff ℝ 2 (side A ρ v) :=
  step_smooth.comp (contDiff_const.sub
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).div_const _))

theorem cap_smooth (A ρ : ℝ) : ContDiff ℝ 2 (cap A ρ) :=
  (side_smooth A ρ 1).add (side_smooth A ρ (-1))

theorem corners_cont (S : Cell) (ρ : ℝ) : Continuous (corners S ρ) :=
  (cap_smooth _ _).continuous.comp (continuous_fst.mul continuous_snd)

theorem cap_nonneg (A ρ t : ℝ) : 0 ≤ cap A ρ t :=
  add_nonneg (step_range _).1 (step_range _).1

theorem cap_limits (hρ : 0 < ρ) (ht : |t| ≤ A) :
    lowLabel ρ (A - |t|) ≤ cap A ρ t ∧ cap A ρ t ≤ 2*lowLabel (4*ρ) (A - |t|) := by
  have ha := abs_le.mp (le_refl |t|)
  have hp := sub_nonneg.mpr ht
  have hl := (step_range (2-(A+1*t)/(2*ρ)))
  have hr := (step_range (2-(A+(-1)*t)/(2*ρ)))
  constructor
  · rcases le_total (2*ρ) (A-|t|) with h | h
    · rw [lowLabel_zero hρ (h.trans (le_abs_self _))]
      exact cap_nonneg A ρ t
    refine (lowLabel_range _ _).2.trans ?_
    have he : 1 ≤ 2 - (A-|t|)/(2*ρ) := by
      have hh := (div_le_one (by positivity : 0 < 2*ρ)).mpr h
      linarith
    unfold cap side
    rcases le_total t 0 with hz | hz
    · rw [abs_of_nonpos hz] at he
      rw [step_one (show 1 ≤ 2-(A+1*t)/(2*ρ) by simpa [sub_neg_eq_add] using he)]
      exact le_add_of_nonneg_right hr.1
    · rw [abs_of_nonneg hz] at he
      rw [step_one (show 1 ≤ 2-(A+(-1)*t)/(2*ρ) by simpa [sub_eq_add_neg] using he)]
      exact le_add_of_nonneg_left hl.1
  · unfold cap side
    rcases le_total (A-|t|) (4*ρ) with h | h
    · rw [lowLabel_full (by positivity) (show |(A - |t|)| ≤ 4*ρ by rwa [abs_of_nonneg hp])]
      linarith only [hl.2,hr.2]
    have he (z : ℝ) (hz : 4*ρ ≤ z) : step (2-z/(2*ρ)) = 0 :=
      step_zero (sub_nonpos.mpr ((le_div_iff₀ (by positivity)).mpr (by linarith)))
    rw [he (A+1*t) (by linarith), he (A+(-1)*t) (by linarith), add_zero]
    exact mul_nonneg (by norm_num) (lowLabel_range _ _).1

private theorem side_rate (A : ℝ) (hρ : 0 < ρ) {v : ℝ} (hv : |v| = 1) (t : ℝ) :
    ρ^2 * |deriv (deriv (side A ρ v)) t| ≤ 1008 := by
  let f := fun u => 2-(A+v*u)/(2*ρ)
  have hd (u : ℝ) : HasDerivAt f (-(v/(2*ρ))) u := by
    simpa only [mul_one] using (((((hasDerivAt_id' u).const_mul v).const_add A).div_const
      (2*ρ)).const_sub 2)
  have he (u : ℝ) : deriv (side A ρ v) u = deriv step (f u) * (-(v/(2*ρ))) :=
    ((step_smooth.differentiable (by decide) _).hasDerivAt.comp u (hd u)).deriv
  have hh := (((deriv_smooth step_smooth).differentiable one_ne_zero _).hasDerivAt.comp t
    (hd t)).mul_const (-(v/(2*ρ)))
  simp only [Function.comp_apply] at hh
  rw [funext he,hh.deriv]
  simp only [abs_mul,abs_neg,abs_div,hv,abs_of_pos (by positivity : 0 < 2*ρ)]
  field_simp
  linarith only [(step_rates (f t)).2]

theorem cap_rate (A : ℝ) (hρ : 0 < ρ) (t : ℝ) :
    ρ^2 * |deriv (deriv (cap A ρ)) t| ≤ 2016 := by
  have hf (v : ℝ) := side_smooth A ρ v
  have hd (v x : ℝ) := ((hf v).differentiable (by decide) x).hasDerivAt
  have hh (v : ℝ) := ((deriv_smooth (hf v)).differentiable one_ne_zero t).hasDerivAt
  have he (u : ℝ) : deriv (cap A ρ) u =
      deriv (side A ρ 1) u + deriv (side A ρ (-1)) u := ((hd 1 u).fun_add (hd (-1) u)).deriv
  rw [funext he, ((hh 1).fun_add (hh (-1))).deriv]
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)).trans (by
    linarith only [side_rate A hρ (v := 1) abs_one t,
      side_rate A hρ (v := -1) (by norm_num) t])

theorem label_motion (hs : F.steady K) (hv : K.V = 0) {p : ℝ → ℝ} (hp : ContDiff ℝ 2 p) :
    F.Tests (fun z => p (z.1*z.2)) (fun z => S.a^2 *
      (deriv (deriv p) (z.1.val*z.2.val)*(z.1.val^2+z.2.val^2))) := by
  have he := weighted_product (f := fun _ => 1) (g := fun _ => 1) hs
    contDiff_const contDiff_const hp
  have h₁ : carried p (fun _ => 1) (fun _ => 1) = fun z => p (z.1*z.2) := by
    ext; simp [carried]
  have h₂ : mix K p (deriv p) (deriv (deriv p)) (fun _ => 1) (fun _ => 1) = fun z =>
      S.a^2 * (deriv (deriv p) (z.1.val*z.2.val)*(z.1.val^2+z.2.val^2)) := by
    funext z
    obtain ⟨hl,hr⟩ := Coefficients.motionless hv z
    simp [mix,Coefficients.operate,projected,slopeCost,curvature,hl,hr]
    ring
  rwa [h₁,h₂] at he

theorem cap_error (hθ : 0 ≤ θ) (ht : θ ≤ Θ) (hk : K.guided θ) (hv : K.V = 0)
    (hs : F.steady K) (hρ : 0 < ρ) :
    |F.net (corners S ρ)| ≤ 2016*reserve S.R S.Q Θ*(S.a/ρ)^2 := by
  refine (integrated (ρ := ρ) (J := 0) hθ hk hs (by norm_num : (0:ℝ) ≤ 2016)
    (label_motion hs hv (cap_smooth (S.R*S.Q) ρ)) ?_).trans ?_
  · intro z
    simp only [budget, zero_mul, zero_div, add_zero, abs_mul, abs_of_nonneg (sq_nonneg S.a),
      abs_of_nonneg (add_nonneg (sq_nonneg z.1.val) (sq_nonneg z.2.val))]
    rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (cap_rate (S.R*S.Q) hρ (z.1.val*z.2.val))
      (show 0 ≤ S.a^2*(z.1.val^2+z.2.val^2) by positivity)]
  · simp only [penalty, zero_mul, zero_div, add_zero]
    have hh := radial_le F hθ ht hv
    gcongr

end Axis

end Fusion.Transport
