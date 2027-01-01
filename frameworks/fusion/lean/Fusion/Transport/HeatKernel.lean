module

public import Fusion.Transport.Resolution

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

variable {d t v : ℝ}

theorem kernel_pos (t d v : ℝ) : 0 < kernel t d v := by
  unfold kernel
  positivity

theorem kernel_one (t d v : ℝ) : kernel t d v ≤ 1 :=
  (div_le_one (by positivity : 0 < 1+((v-t)/d)^2)).mpr (le_add_of_nonneg_right (sq_nonneg _))

theorem kernel_half (hd : 0 < d) (hv : |v-t| ≤ d) : 1/2 ≤ kernel t d v := by
  have he : |(v-t)/d| ≤ 1 := by rw [abs_div,abs_of_pos hd]; exact (div_le_one hd).mpr hv
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,one_pow] at hh
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem kernel_smooth (t d : ℝ) : ContDiff ℝ 2 (kernel t d) :=
  contDiff_const.div (contDiff_const.add (((contDiff_id.sub contDiff_const).div_const _).pow 2))
    (fun z => (by positivity : 0 < 1+((z-t)/d)^2).ne')

def profile (z : ℝ) : ℝ := 1/(1+z^2)

theorem profile_first (z : ℝ) :
    HasDerivAt profile (-2*z/(1+z^2)^2) z := by
  have hd := ((hasDerivAt_id' z).pow 2).const_add 1
  convert (hasDerivAt_const z (1:ℝ)).div hd (by positivity : 0 < 1+z^2).ne' using 1
  · rfl
  simp only [Pi.pow_apply]
  ring

theorem profile_second (z : ℝ) :
    deriv (deriv profile) z = (6*z^2-2)/(1+z^2)^3 := by
  rw [show deriv profile = fun x => -2*x/(1+x^2)^2 from funext fun x => (profile_first x).deriv]
  have hu := (hasDerivAt_id' z).const_mul (-2)
  have hv := (((hasDerivAt_id' z).pow 2).const_add 1).pow 2
  refine (hu.div hv (by positivity : 0 < (1+z^2)^2).ne').deriv.trans ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem profile_rates (z : ℝ) :
    |deriv profile z| ≤ profile z ∧ |deriv (deriv profile) z| ≤ 6*profile z := by
  have hp : 0 < 1+z^2 := by positivity
  rw [(profile_first z).deriv,profile_second,profile]
  constructor
  · rw [abs_div,abs_of_pos (by positivity : 0 < (1+z^2)^2),div_le_div_iff₀ (by positivity) hp]
    exact (mul_le_mul_of_nonneg_right
      (abs_le.mpr ⟨by linarith [sq_nonneg (z-1)], by linarith [sq_nonneg (z+1)]⟩ :
        |-2*z| ≤ 1+z^2) hp.le).trans (le_of_eq (by ring))
  · rw [abs_div,abs_of_pos (by positivity : 0 < (1+z^2)^3),← mul_div_assoc,
      div_le_div_iff₀ (by positivity) hp]
    have h : |6*z^2-2| ≤ 6*(1+z^2)^2 := by
      rw [abs_le]
      constructor <;> nlinarith only [sq_nonneg z,sq_nonneg (z^2)]
    exact (mul_le_mul_of_nonneg_right h hp.le).trans (le_of_eq (by ring))

theorem kernel_rates (hd : 0 < d) (t v : ℝ) :
    |deriv (kernel t d) v| ≤ kernel t d v/d ∧
    |deriv (deriv (kernel t d)) v| ≤ 6*kernel t d v/d^2 := by
  have hf : ContDiff ℝ 2 profile :=
    contDiff_const.div (contDiff_const.add (contDiff_id.pow 2))
      (fun z => (by positivity : 0 < 1+z^2).ne')
  have hh (x : ℝ) := ((hasDerivAt_id' x).sub_const t).div_const d
  have he := composition_rates hf (d := fun _ => 1/d) hh (hasDerivAt_const v (1/d))
  change deriv (kernel t d) v = _ ∧ deriv (deriv (kernel t d)) v = _ at he
  rw [he.1,he.2,mul_zero,add_zero,abs_mul,abs_mul,abs_pow,abs_of_pos (one_div_pos.mpr hd)]
  obtain ⟨hl,hu⟩ := profile_rates ((v-t)/d)
  constructor
  · exact (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 1/d)).trans
      (le_of_eq (by rw [mul_one_div];rfl))
  · exact (mul_le_mul_of_nonneg_right hu (sq_nonneg (1/d))).trans
      (le_of_eq (by rw [div_pow,one_pow,mul_one_div];rfl))

end Island

end Fusion.Transport
