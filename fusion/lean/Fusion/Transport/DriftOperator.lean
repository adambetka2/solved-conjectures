module

public import Fusion.Transport.LabelMoment

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {u w : Test} {v : Flow S} {k θ : ℝ}

theorem moving_add (k θ : ℝ) (v : Flow S) (hu : ContDiff ℝ 2 u)
    (hw : ContDiff ℝ 2 w) (z : Rect S) :
    moving k θ v (u+w) z = moving k θ v u z + moving k θ v w z := by
  have hd (i : ℝ) : deriv (diagonal z.1 z.2 i (u+w)) 0 =
      deriv (diagonal z.1 z.2 i u) 0 + deriv (diagonal z.1 z.2 i w) 0 :=
    deriv_add ((diagonal_smooth hu _ _ _).differentiable (by decide) _)
      ((diagonal_smooth hw _ _ _).differentiable (by decide) _)
  simp only [moving,generator_add k θ hu hw,advection,hd]
  ring

theorem moving_scale (k θ : ℝ) (v : Flow S) (hu : ContDiff ℝ 2 u)
    (c : ℝ) (z : Rect S) :
    moving k θ v (c • u) z = c*moving k θ v u z := by
  have hd (i : ℝ) : deriv (diagonal z.1 z.2 i (c • u)) 0 =
      c * deriv (diagonal z.1 z.2 i u) 0 :=
    deriv_const_mul c ((diagonal_smooth hu _ _ _).differentiable (by decide) _)
  simp only [moving,generator_scale k θ hu,advection,hd]
  ring

theorem moving_floor (ha : admissible S k θ) (v : Flow S) (hu : ContDiff ℝ 2 u)
    (z : Rect S) (h : IsLocalMin u (point z)) : 0 ≤ moving k θ v u z := by
  have hd (i : ℝ) : IsLocalMin (diagonal z.1 z.2 i u) 0 := by
    let l (t : ℝ) := (z.1.val+t,z.2.val+i*t)
    have hc : Continuous l := by unfold l; fun_prop
    rw [show point z = l 0 by simp [l,point]] at h
    exact h.comp_continuous hc.continuousAt
  simp only [moving,advection,(hd _).deriv_eq_zero,mul_zero,add_zero,zero_div]
  exact generator_floor ha hu z h

theorem moving_continuous (ha : admissible S k θ) (hv : Continuous v)
    (hu : ContDiff ℝ 2 u) : Continuous (moving k θ v u) := by
  have hp : Continuous (@point S) := continuous_fst.subtypeVal.prodMk continuous_snd.subtypeVal
  have hd (i : ℝ) : Continuous (fun z : Rect S => deriv (diagonal z.1 z.2 i u) 0) := by
    have hc : ContDiff ℝ 2 (Function.uncurry fun z : ℝ × ℝ => diagonal z.1 z.2 i u) :=
      hu.comp ((contDiff_fst.fst.add contDiff_snd).prodMk
        (contDiff_fst.snd.add (contDiff_const.mul contDiff_snd)))
    exact (derivatives_at_zero hc).1.comp hp
  exact (generator_continuous ha hu).add ((((hv.fst.add hv.snd).mul (hd 1)).add
    ((hv.fst.sub hv.snd).mul (hd (-1)))).div_const _)

theorem flow_pair {x y p q ν : ℝ} (hn : 0 ≤ ν) (hv : p^2+q^2 ≤ ν^2*(x^2+y^2)) :
    |x*p+y*q| ≤ ν*(x^2+y^2) := by
  have he := mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ x^2+y^2)
  have hc : (x*p+y*q)^2 ≤ (ν*(x^2+y^2))^2 := by linarith only [he,sq_nonneg (x*q-y*p)]
  exact (sq_le_sq.mp hc).trans_eq (abs_of_nonneg (by positivity))

theorem flow_cross {ν : ℝ} (hv : limited v ν) (z : Rect S) :
    |z.2.val*(v z).1+z.1.val*(v z).2| ≤ ν*(z.1.val^2+z.2.val^2) := by
  rw [add_comm (z.1.val^2)]
  exact flow_pair hv.1 (by rw [add_comm (z.2.val^2)]; exact hv.2 z)

end Island

end Fusion.Transport
