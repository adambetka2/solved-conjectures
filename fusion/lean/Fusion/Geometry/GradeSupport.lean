module

public import Fusion.Geometry.GradeHinge
public import Fusion.Transport.MarkedOperator

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Optic

open Set Real Transport Island

open CellTest MeasureTheory

variable {O : Optic} {j J r x y z u v t h s Ω β γ ζ ε ω : ℝ} {c : Cell} {F : Flux c}
variable {f g : ℝ → ℝ} {e d : ℝ}

structure residualTest (O : Optic) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  first : ∀ x, |x| ≤ O.H.R^2 → |deriv f x| ≤ 5/O.H.R^2
  second : ∀ x, |x| ≤ O.H.R^2 → -(2/O.H.R^4) ≤ deriv (deriv f) x

def supportAt (O : Optic) (j y e z x : ℝ) :=
  e*(O.compensated j y z+O.gradientAt j y z*(x-z))-1/O.H.R^4*(x-z)^2

theorem support_rate (O : Optic) (j y e z x : ℝ) : HasDerivAt (O.supportAt j y e z)
    (e*O.gradientAt j y z-2/O.H.R^4*(x-z)) x := by
  have hh := (hasDerivAt_id' x).sub_const z
  convert ((((hh.const_mul (O.gradientAt j y z)).const_add (O.compensated j y z)).const_mul e).sub
    ((hh.fun_pow 2).const_mul (1/O.H.R^4))) using 1
  · rfl
  norm_num
  ring

theorem support_test (hj : j ∈ Icc O.lo O.hi) (hy : y ∈ O.extent) (he : |e| = 1)
    (hz : |z| ≤ O.H.R^2) : O.residualTest (O.supportAt j y e z) := by
  have hr := O.H.span
  refine ⟨by unfold supportAt; fun_prop,fun x hx => ?_,fun x _ => ?_⟩
  · have hh : |x-z| ≤ 2*O.H.R^2 := by linarith only [abs_sub x z,hx,hz]
    rw [(O.support_rate j y e z x).deriv]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,he,one_mul,abs_mul,abs_of_pos (by positivity : 0 < 2/O.H.R^4)]
    refine (add_le_add (gradient_cap hj hy z)
      (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2/O.H.R^4))).trans_eq ?_
    field_simp
    ring
  rw [show deriv (O.supportAt j y e z) = _ from funext fun a => (O.support_rate j y e z a).deriv]
  rw [(((hasDerivAt_id' x).sub_const z).const_mul (2/O.H.R^4) |>.const_sub
      (e*O.gradientAt j y z)).deriv]
  simp

theorem support_below (hj : j ∈ Icc O.lo O.hi) (hy : y ∈ O.extent) (he : |e| = 1)
    (hz : |z| ≤ O.H.R^2) (hx : |x| ≤ O.H.R^2) :
    O.supportAt j y e z x ≤ e*O.compensated j y x := by
  have hv := grade_rest hj hy hx hz
  have h := le_abs_self (-(e*(O.compensated j y x-O.compensated j y z-O.gradientAt j y z*(x-z))))
  rw [abs_neg,abs_mul,he,one_mul] at h
  unfold supportAt
  linarith only [h,hv]

end Fusion.Geometry.Optic
