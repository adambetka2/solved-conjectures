module

public import Fusion.Transport.LabelClosure

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Gate

open CellTest

variable {x : ℝ}

def step (x : ℝ) : ℝ :=
  rise 3 x * (10 - 15*x + 6*x^2) - rise 3 (x-1) * (1 + 3*x + 6*x^2)

theorem step_smooth : ContDiff ℝ 2 step := by
  have hc := rise_smooth (n := 3) le_rfl
  exact (hc.mul ((contDiff_const.sub (contDiff_const.mul contDiff_id)).add
    (contDiff_const.mul (contDiff_id.pow 2)))).sub
    ((hc.comp (contDiff_id.sub contDiff_const)).mul
      ((contDiff_const.add (contDiff_const.mul contDiff_id)).add
        (contDiff_const.mul (contDiff_id.pow 2))))

theorem step_zero (h : x ≤ 0) : step x = 0 := by
  simp [step, rise, max_eq_right h, max_eq_right (by linarith : x-1 ≤ 0)]

theorem step_one (h : 1 ≤ x) : step x = 1 := by
  simp only [step, rise, max_eq_left (by linarith : 0 ≤ x), max_eq_left (sub_nonneg.mpr h)]
  ring

theorem step_range (x : ℝ) : 0 ≤ step x ∧ step x ≤ 1 := by
  rcases le_total x 0 with h | h
  · rw [step_zero h]
    exact ⟨le_rfl, zero_le_one⟩
  rcases le_total 1 x with he | he
  · rw [step_one he]
    exact ⟨zero_le_one, le_rfl⟩
  simp only [step, rise, max_eq_left h, max_eq_right (sub_nonpos.mpr he)]
  have hp : 0 ≤ 10 - 15*x + 6*x^2 := by nlinarith [sq_nonneg (x-1)]
  have hn : 0 ≤ 1 + 3*x + 6*x^2 := by positivity
  have ht := mul_nonneg (pow_nonneg h 3) hp
  have hu := mul_nonneg (pow_nonneg (sub_nonneg.mpr he) 3) hn
  constructor <;> linarith only [ht,hu]

private theorem step_first (x : ℝ) :
    deriv step x = 30 * rise 2 x * rise 2 (1-x) := by
  have hd := hasDerivAt_id' x
  have h₂ := (hd.fun_pow 2).const_mul 6
  have hl := (rise_deriv 1 x).fun_mul (((hd.const_mul 15).const_sub 10).add h₂)
  have hr := ((rise_deriv 1 _).comp x (hd.sub_const 1)).fun_mul
    (((hd.const_mul 3).const_add 1).add h₂)
  refine (hl.sub hr).deriv.trans ?_
  simp only [rise, Function.comp_apply, Pi.add_apply, Nat.cast_ofNat,
    Nat.reduceAdd, Nat.reduceSub]
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, max_eq_right (by linarith : x-1 ≤ 0)]
    ring
  rcases le_total x 1 with hy | hy
  · rw [max_eq_left hx, max_eq_right (sub_nonpos.mpr hy), max_eq_left (sub_nonneg.mpr hy)]
    ring
  · rw [max_eq_left hx, max_eq_left (sub_nonneg.mpr hy), max_eq_right (sub_nonpos.mpr hy)]
    ring

private theorem step_second (x : ℝ) :
    deriv (deriv step) x = 60 * max x 0 * max (1-x) 0 * (1 - 2*x) := by
  rw [funext step_first]
  have hr := (rise_deriv 0 _).comp x ((hasDerivAt_id' x).const_sub 1)
  refine (((rise_deriv 0 x).const_mul 30).fun_mul hr).deriv.trans ?_
  simp only [rise, Function.comp_apply, Nat.cast_ofNat,
    Nat.reduceAdd, pow_one]
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx]
    ring
  rcases le_total x 1 with hy | hy
  · rw [max_eq_left hx, max_eq_left (sub_nonneg.mpr hy)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr hy)]
    ring

theorem step_rates (x : ℝ) : |deriv step x| ≤ 2 ∧ |deriv (deriv step) x| ≤ 15 := by
  rw [step_first, step_second, rise, rise]
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx]
    norm_num
  rcases le_total 1 x with hy | hy
  · rw [max_eq_right (sub_nonpos.mpr hy)]
    norm_num
  rw [max_eq_left hx, max_eq_left (sub_nonneg.mpr hy)]
  have ht : x * (1-x) ≤ 1/4 := by nlinarith [sq_nonneg (x - 1/2)]
  have hp := mul_nonneg hx (sub_nonneg.mpr hy)
  have hq := pow_le_pow_left₀ hp ht 2
  have hu : |1 - 2*x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  constructor
  · rw [abs_of_nonneg (by positivity)]
    linarith
  · rw [abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ 60 * x * (1-x))]
    linarith [mul_le_mul_of_nonneg_left hu hp]

def mask (x : ℝ) : ℝ := step (x-1) + step (-x-1)

theorem mask_smooth : ContDiff ℝ 2 mask :=
  (step_smooth.comp (contDiff_id.sub contDiff_const)).add
    (step_smooth.comp (contDiff_id.neg.sub contDiff_const))

theorem mask_range (x : ℝ) : 0 ≤ mask x ∧ mask x ≤ 1 := by
  rcases le_total x 0 with hx | hx
  · rw [mask, step_zero (by linarith : x-1 ≤ 0), zero_add]
    exact step_range _
  · rw [mask, step_zero (by linarith : -x-1 ≤ 0), add_zero]
    exact step_range _

theorem mask_zero (hx : |x| ≤ 1) : mask x = 0 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  rw [mask, step_zero (by linarith : x-1 ≤ 0), step_zero (by linarith : -x-1 ≤ 0), add_zero]

theorem mask_one (hx : 2 ≤ |x|) : mask x = 1 := by
  rcases le_abs.mp hx with h | h
  · rw [mask, step_one (by linarith : 1 ≤ x-1), step_zero (by linarith : -x-1 ≤ 0), add_zero]
  · rw [mask, step_zero (by linarith : x-1 ≤ 0), step_one (by linarith : 1 ≤ -x-1), zero_add]

theorem mask_rates (x : ℝ) : |deriv mask x| ≤ 4 ∧ |deriv (deriv mask) x| ≤ 30 := by
  have he (f : ℝ → ℝ) (hf : Differentiable ℝ f) (t : ℝ) :
      HasDerivAt (fun z => f (z-1)) (deriv f (t-1)) t ∧
      HasDerivAt (fun z => f (-z-1)) (-deriv f (-t-1)) t := by
    have hl := (hf _).hasDerivAt.comp t ((hasDerivAt_id' t).sub_const 1)
    have hr := (hf _).hasDerivAt.comp t ((hasDerivAt_id' t).neg.sub_const 1)
    rw [mul_one] at hl
    rw [mul_neg_one] at hr
    exact ⟨hl,hr⟩
  have h (t : ℝ) : deriv mask t = deriv step (t-1) + -deriv step (-t-1) :=
    let j := he step (step_smooth.differentiable (by decide)) t
    (j.1.add j.2).deriv
  have hd := he (deriv step) ((deriv_smooth step_smooth).differentiable one_ne_zero) x
  have h₂ : deriv (deriv mask) x = deriv (deriv step) (x-1) + - -deriv (deriv step) (-x-1) := by
    rw [funext h]
    exact (hd.1.add hd.2.neg).deriv
  rw [h₂, h, neg_neg]
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith [(step_rates (x-1)).1, (step_rates (-x-1)).1]
  · refine (abs_add_le _ _).trans ?_
    linarith [(step_rates (x-1)).2, (step_rates (-x-1)).2]

end Gate

end Fusion.Transport
