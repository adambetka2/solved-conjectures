module

public import Fusion.Transport.OutletPad

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Gate Filter Topology

def shutter (ρ x : ℝ) : ℝ := Gate.step ((x-ρ)/ρ)

def flattened (ρ t x : ℝ) : ℝ := shutter ρ x*(x-t)

def broad (ρ t d x : ℝ) : ℝ := kernel 0 d (flattened ρ t x)

def trim (ρ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := shutter ρ x*f x

variable {ρ x t d A : ℝ} {f : ℝ → ℝ}

theorem shutter_smooth (ρ : ℝ) : ContDiff ℝ 2 (shutter ρ) :=
  step_smooth.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem flattened_smooth (ρ t : ℝ) : ContDiff ℝ 2 (flattened ρ t) :=
  (shutter_smooth ρ).mul (contDiff_id.sub contDiff_const)

theorem broad_smooth (ρ t d : ℝ) : ContDiff ℝ 2 (broad ρ t d) :=
  (kernel_smooth 0 d).comp (flattened_smooth ρ t)

theorem trim_smooth (ρ : ℝ) (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (trim ρ f) :=
  (shutter_smooth ρ).mul hf

theorem shutter_range (ρ x : ℝ) : 0 ≤ shutter ρ x ∧ shutter ρ x ≤ 1 := step_range _

theorem shutter_off (hρ : 0 < ρ) (hx : x < ρ) : shutter ρ =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [gt_mem_nhds hx] with y hy
  exact step_zero (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (le_of_lt (show y < ρ from hy))) hρ.le)

theorem shutter_on (hρ : 0 < ρ) (hx : 2*ρ ≤ x) : shutter ρ x = 1 :=
  step_one ((le_div_iff₀ hρ).mpr (by linarith only [hx]))

theorem broad_off (hρ : 0 < ρ) (hx : x < ρ) (t d : ℝ) :
    broad ρ t d =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [shutter_off hρ hx] with y hy
  simp [broad,flattened,hy,kernel]

theorem trim_off (hρ : 0 < ρ) (hx : x < ρ) (f : ℝ → ℝ) :
    trim ρ f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [shutter_off hρ hx] with y hy
  simp [trim,hy]

theorem broad_on (hρ : 0 < ρ) (hx : 2*ρ ≤ x) (t d : ℝ) : broad ρ t d x = kernel t d x := by
  simp [broad,flattened,shutter_on hρ hx,kernel]

theorem trim_on (hρ : 0 < ρ) (hx : 2*ρ ≤ x) (f : ℝ → ℝ) : trim ρ f x = f x := by
  simp [trim,shutter_on hρ hx]

theorem broad_le (ρ t d x : ℝ) : kernel t d x ≤ broad ρ t d x := by
  have he := shutter_range ρ x
  have hh : shutter ρ x^2 ≤ 1 := by simpa using pow_le_pow_left₀ he.1 he.2 2
  rw [broad,kernel,kernel,flattened,sub_zero,mul_div_assoc,mul_pow]
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add_right (mul_le_of_le_one_left (sq_nonneg _) hh) _)

theorem trim_le (ρ : ℝ) (hf : 0 ≤ f x) : trim ρ f x ≤ f x :=
  mul_le_of_le_one_left hf (shutter_range ρ x).2

theorem shutter_rates (hρ : 0 < ρ) (x : ℝ) :
    |deriv (shutter ρ) x| ≤ 2/ρ ∧ |deriv (deriv (shutter ρ)) x| ≤ 15/ρ^2 := by
  have hd (t : ℝ) := ((hasDerivAt_id' t).sub_const ρ).div_const ρ
  have he := composition_rates step_smooth (d := fun _ => 1/ρ) hd (hasDerivAt_const x (1/ρ))
  change deriv (shutter ρ) x = _ ∧ deriv (deriv (shutter ρ)) x = _ at he
  rw [he.1,he.2,mul_zero,add_zero,abs_mul,abs_mul,abs_pow,abs_of_pos (one_div_pos.mpr hρ)]
  obtain ⟨hl,hu⟩ := step_rates ((x-ρ)/ρ)
  constructor
  · exact (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 1/ρ)).trans
      (le_of_eq (by rw [mul_one_div]))
  exact (mul_le_mul_of_nonneg_right hu (sq_nonneg (1/ρ))).trans
    (le_of_eq (by rw [div_pow,one_pow,mul_one_div]))

def flattenedCost (A ρ : ℝ) : ℝ := 2/ρ*(2*A)+1 + (15/ρ^2*(2*A)+2*(2/ρ))

theorem flattened_rates (hρ : 0 < ρ) (hx : |x| ≤ A) (ht : |t| ≤ A) :
    |deriv (flattened ρ t) x| ≤ flattenedCost A ρ ∧
    |deriv (deriv (flattened ρ t)) x| ≤ flattenedCost A ρ := by
  have hd (x : ℝ) := ((hasDerivAt_id' x).sub_const t).deriv
  have hs : ContDiff ℝ 2 (fun z : ℝ => z-t) := contDiff_id.sub contDiff_const
  have he := product_rates (shutter_smooth ρ) hs x
  change deriv (flattened ρ t) x = _ ∧ deriv (deriv (flattened ρ t)) x = _ at he
  have hA := (abs_nonneg x).trans hx
  have hl := (abs_sub _ _).trans (add_le_add hx ht)
  rw [← two_mul A] at hl
  obtain ⟨h₁,h₂⟩ := shutter_rates hρ x
  have hu := shutter_range ρ x
  rw [he.1,he.2,funext hd,deriv_const,mul_one,mul_one,mul_zero,add_zero]
  unfold flattenedCost
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hu.1]
    exact (add_le_add (mul_le_mul h₁ hl (abs_nonneg _) (by positivity)) hu.2).trans
      (le_add_of_nonneg_right (by positivity))
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (add_le_add (mul_le_mul h₂ hl (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left h₁ (by norm_num))).trans (le_add_of_nonneg_left (by positivity))

end Island

end Fusion.Transport
