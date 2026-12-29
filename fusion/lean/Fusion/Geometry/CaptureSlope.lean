module

public import Fusion.Geometry.CaptureGate

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Geometry.Flight

open Set Real Transport Island

open MeasureTheory CellTest Gate Filter Topology

variable {c : Cell} {F : Flux c} {d : DriveRange} {v : Flow c} {M : Margins}
    {k θ β ω e b w x y q r : ℝ}

theorem incline_slope (r : ℝ) (n : ℕ) (hx : 0 < x) :
    HasDerivAt (incline r n) (n*(r/x)^n/x) x := by
  have ht := ((hasDerivAt_const x r).div (hasDerivAt_id' x) hx.ne').fun_pow n
  refine (ht.const_sub 1).congr_deriv ?_
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one,pow_succ,Pi.div_apply]
    field_simp
    ring

theorem incline_curve (r : ℝ) (n : ℕ) (hx : 0 < x) :
    HasDerivAt (deriv (incline r n)) (-((n:ℝ)+1)*deriv (incline r n) x/x) x := by
  have hi := incline_slope r n hx
  have he : deriv (incline r n) =ᶠ[𝓝 x] fun y => n*(1-incline r n y)/y := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [(incline_slope r n hy).deriv,incline,sub_sub_cancel]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  refine (((hi.const_sub 1).const_mul (n:ℝ)).div (hasDerivAt_id' x) hx.ne').congr_deriv ?_
  rw [hi.deriv,incline,sub_sub_cancel]
  field_simp
  ring

theorem inlet_slope (r : ℝ) (n : ℕ) (hx : 0 < x) :
    deriv (rise 3 ∘ incline r n) x =
      3*rise 2 (incline r n x)*deriv (incline r n) x := by
  have hi := incline_slope r n hx
  have hh := ((rise_deriv 1 (incline r n x)).comp x hi).deriv
  rw [hi.deriv]
  norm_num at hh
  exact hh

theorem inlet_curve (hr : 0 < r) (n : ℕ) (hx : r ≤ x) :
    0 ≤ deriv (inlet r n) x ∧
    0 ≤ x*deriv (deriv (inlet r n)) x+((n:ℝ)+1)*deriv (inlet r n) x := by
  have hx' := hr.trans_le hx
  let f := incline r n
  have hi := incline_slope r n hx'
  have hu : HasDerivAt f (deriv f x) x := hi.differentiableAt.hasDerivAt
  have hv := incline_curve r n hx'
  have ht := ((rise_deriv 0 (f x)).comp x hu).const_mul 3
  have he : deriv (inlet r n) =ᶠ[𝓝 x] fun y => 3*rise 2 (f y)*deriv f y := by
    refine (inlet_active hr n hx).deriv.trans ?_
    filter_upwards [lt_mem_nhds hx'] with y hy
    exact inlet_slope r n hy
  rw [he.deriv_eq,he.eq_of_nhds]
  have hp : 0 ≤ deriv f x := by rw [show f = _ from rfl,hi.deriv]; positivity
  have h₂ : 0 ≤ rise 2 (f x) := sq_nonneg _
  have h₁ : 0 ≤ rise 1 (f x) := pow_nonneg (le_max_right _ _) _
  refine ⟨by positivity,?_⟩
  have hm := (ht.fun_mul hv).deriv
  simp only [Function.comp_apply,Nat.cast_ofNat,Nat.zero_add] at hm
  rw [hm]
  change 0 ≤ x * (3*(2*rise 1 (f x)*deriv f x)*deriv f x +
    3*rise 2 (f x)*(-((n:ℝ)+1)*deriv f x/x)) + ((n:ℝ)+1)*(3*rise 2 (f x)*deriv f x)
  field_simp
  linarith only [show 0 ≤ x^2*rise 1 (f x)*(deriv f x)^2 by positivity,
    show 0 ≤ x*rise 1 (f x)*(deriv f x)^2 by positivity]

end Fusion.Geometry.Flight
