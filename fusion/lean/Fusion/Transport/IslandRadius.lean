module

public import Fusion.Transport.IslandProduct

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

def potential (k : ℝ) : Test := fun z => radius k z.1 z.2

theorem potential_smooth (k : ℝ) : ContDiff ℝ 2 (potential k) := by
  unfold potential radius
  fun_prop

private theorem radius_rates {f d : ℝ → ℝ} {e : ℝ} (k : ℝ)
    (hf : ∀ t, HasDerivAt f (d t) t) (hd : HasDerivAt d e 0) :
    deriv (fun t => f t + k^2*(f t)^2) 0 = (1+2*k^2*f 0)*d 0 ∧
    deriv (deriv (fun t => f t + k^2*(f t)^2)) 0 = (1+2*k^2*f 0)*e + 2*k^2*(d 0)^2 := by
  have he : deriv (fun t => f t + k^2*(f t)^2) = fun t => (1+2*k^2*f t)*d t := by
    funext t
    refine ((hf t).add (((hf t).pow 2).const_mul (k^2))).deriv.trans ?_
    ring
  rw [he]
  refine ⟨rfl,((((hf 0).const_mul (2*k^2)).const_add 1).mul hd).deriv.trans ?_⟩
  ring

theorem flow_square (x y t : ℝ) :
    HasDerivAt (fun t => (x*exp t)^2 + (y*exp (-t))^2)
      (2*((x*exp t)^2 - (y*exp (-t))^2)) t := by
  convert ((flow_left x t).pow 2).add ((flow_right y t).pow 2) using 1
  ring

theorem orbit_radius (k x y : ℝ) :
    deriv (orbit x y (potential k)) 0 = (1+2*k^2*(x^2+y^2))*(2*(x^2-y^2)) ∧
    deriv (deriv (orbit x y (potential k))) 0 =
      (1+2*k^2*(x^2+y^2))*(4*(x^2+y^2)) + 2*k^2*(2*(x^2-y^2))^2 := by
  have he : HasDerivAt (fun t => 2*((x*exp t)^2 - (y*exp (-t))^2)) (4*(x^2+y^2)) 0 := by
    convert (((flow_left x 0).pow 2).sub ((flow_right y 0).pow 2)).const_mul 2 using 1
    simp only [neg_zero,exp_zero,mul_one]
    ring
  have h := radius_rates k (flow_square x y) he
  simp only [exp_zero,neg_zero,mul_one] at h
  exact h

theorem diagonal_radius (k x y i : ℝ) :
    deriv (diagonal x y i (potential k)) 0 = (1+2*k^2*(x^2+y^2))*(2*(x+i*y)) ∧
    deriv (deriv (diagonal x y i (potential k))) 0 =
      (1+2*k^2*(x^2+y^2))*(2*(1+i^2)) + 2*k^2*(2*(x+i*y))^2 := by
  have dx (t : ℝ) := (hasDerivAt_id' t).const_add x
  have dy (t : ℝ) := ((hasDerivAt_id' t).const_mul i).const_add y
  have hf (t : ℝ) : HasDerivAt (fun t => (x+t)^2 + (y+i*t)^2)
      (2*((x+t)+i*(y+i*t))) t := by
    convert ((dx t).pow 2).add ((dy t).pow 2) using 1
    ring
  have hd : HasDerivAt (fun t => 2*((x+t)+i*(y+i*t))) (2*(1+i^2)) 0 := by
    convert ((dx 0).add ((dy 0).const_mul i)).const_mul 2 using 1
    ring
  have h := radius_rates k hf hd
  simp only [mul_zero,add_zero] at h
  exact h

theorem radial_transverse (k x y : ℝ) : perpendicular k (potential k) x y =
    4*heightSq k x y*(1+2*k^2*(x^2+y^2)) + 4*k^2*((x-y)^2+heightSq k x y*(x+y)^2) := by
  rw [perpendicular,(diagonal_radius k x y (-1)).2,(diagonal_radius k x y 1).2,
    (diagonal_radius k x y 1).1,heightSq]
  ring

end Island

end Fusion.Transport
