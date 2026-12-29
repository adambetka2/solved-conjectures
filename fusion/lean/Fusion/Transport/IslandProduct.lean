module

public import Fusion.Transport.IslandOperator

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {f g : ℝ → ℝ}

theorem flow_left (x t : ℝ) : HasDerivAt (fun s => x * exp s) (x * exp t) t :=
  (hasDerivAt_exp t).const_mul x

theorem flow_right (y t : ℝ) : HasDerivAt (fun s => y * exp (-s)) (-(y * exp (-t))) t := by
  convert ((hasDerivAt_id' t).neg.exp).const_mul y using 1
  simp

private theorem product_first (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x y t : ℝ) :
    deriv (orbit x y (tensor f g)) t =
      deriv f (x*exp t)*(x*exp t)*g (y*exp (-t)) +
        f (x*exp t)*(deriv g (y*exp (-t))*(-(y*exp (-t)))) :=
  (((hf.differentiable (by decide) _).hasDerivAt.comp t (flow_left x t)).mul
    ((hg.differentiable (by decide) _).hasDerivAt.comp t (flow_right y t))).deriv

private theorem product_second (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x y : ℝ) :
    deriv (deriv (orbit x y (tensor f g))) 0 =
      x^2*deriv (deriv f) x*g y + y^2*f x*deriv (deriv g) y -
        2*x*y*deriv f x*deriv g y + x*deriv f x*g y + y*f x*deriv g y := by
  have dx := flow_left x 0
  have dy := flow_right y 0
  have df := (hf.differentiable (by decide) _).hasDerivAt.comp 0 dx
  have dg := (hg.differentiable (by decide) _).hasDerivAt.comp 0 dy
  have ddf := ((deriv_smooth hf).differentiable one_ne_zero _).hasDerivAt.comp 0 dx
  have ddg := ((deriv_smooth hg).differentiable one_ne_zero _).hasDerivAt.comp 0 dy
  rw [funext (product_first hf hg x y)]
  refine (((ddf.mul dx).mul dg).add (df.mul (ddg.mul dy.neg))).deriv.trans ?_
  simp only [Pi.mul_apply,Function.comp_apply,Pi.neg_apply,neg_zero,exp_zero,mul_one]
  ring

theorem generator_tensor (k θ : ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (z : Rect S) :
    generator k θ (tensor f g) z = operate k θ S.a f g z.1 z.2 := by
  have hd (i : ℝ) : diagonal z.1 z.2 i (tensor f g) = along z 1 i (tensor f g) := by
    funext t
    rw [diagonal,along,mul_one,mul_comm i t]
  simp only [generator,parallel,perpendicular,hd,tensor_second hf hg,tensor_deriv hf hg,
    product_second hf hg,product_first hf hg,neg_zero,exp_zero,zero_mul,add_zero,operate,heightSq]
  ring_nf

end Island

end Fusion.Transport
