module

public import Fusion.Transport.QuarticGuide

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

variable {R Q k x y p q ν J : ℝ}

private theorem one_arm (hx : |x| ≤ R) (hy : |y| ≤ Q) (hJ : Q^2 ≤ J) (p : ℝ) :
    x^3*pad Q y*p ≤ R^2*Q^2*J*(|x| * |p|) := by
  have he := mul_le_mul_of_nonneg_left (pad_range hy).2 (sq_nonneg x)
  have hn := (pad_range hy).1
  refine (le_abs_self _).trans ?_
  rw [show x^3*pad Q y*p = x^2*pad Q y*(x*p) by ring,abs_mul,
    abs_of_nonneg (mul_nonneg (sq_nonneg _) hn),abs_mul]
  exact mul_le_mul_of_nonneg_right (he.trans (quartic_cap hx hJ)) (by positivity)

theorem drift_cap (hx : |x| ≤ R) (hy : |y| ≤ Q) (hn : 0 ≤ ν)
    (hv : p^2+q^2 ≤ ν^2*(x^2+y^2)) :
    driftLoss R Q x y p q ≤ 4*ν*R^2*Q^2*max (R^2) (Q^2)*(x^2+y^2) := by
  have hd := flow_pair (x := |x|) (y := |y|) (p := |p|) (q := |q|) hn (by
    simpa only [sq_abs] using hv)
  rw [abs_of_nonneg (by positivity : 0 ≤ |x| * |p|+|y| * |q|),sq_abs,sq_abs] at hd
  have hu := one_arm hx hy (le_max_right (R^2) (Q^2)) p
  have hw := one_arm hy hx (le_max_left (R^2) (Q^2)) q
  unfold driftLoss
  linarith only [hu,hw,mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ R^2*Q^2*max (R^2) (Q^2))]

private theorem mixed_cap (hx : |x| ≤ R) (hy : |y| ≤ Q)
    (hk : k^2*(x+y)^2 ≤ 1/4) :
    16*k^2*(x+y)^2*x^3*y^3 ≤ 2*R^2*Q^2*(x^2+y^2) := by
  have he := mul_le_mul (sq_le_sq.mpr (hx.trans (le_abs_self _)))
    (sq_le_sq.mpr (hy.trans (le_abs_self _))) (sq_nonneg y) (sq_nonneg R)
  have hf : 16*k^2*(x+y)^2 * (x^2*y^2) ≤ 4*(R^2*Q^2) :=
    mul_le_mul (by linarith only [hk]) he (by positivity) (by norm_num)
  have hv : x*y ≤ (x^2+y^2)/2 := by linarith [sq_nonneg (x-y)]
  have hw := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 16*k^2*(x+y)^2 * (x^2*y^2))
  linarith only [hw,mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ (x^2+y^2)/2)]

private theorem side_rate (hR : 0 < R) (hQ : 0 < Q) (hk : 0 ≤ k)
    (hc : k*(R+Q) ≤ 1/2) :
    8*k^2*R^2*Q^2*max (R^2) (Q^2) ≤ (max (R^2) (Q^2))^2 := by
  let J := max (R^2) (Q^2)
  have hj : 0 ≤ J := (sq_nonneg _).trans (le_max_left _ _)
  have hr : R^2 ≤ J := le_max_left _ _
  have hq : Q^2 ≤ J := le_max_right _ _
  have he : 2*R^2*Q^2 ≤ (R+Q)^2*J := by
    linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg Q),
      mul_le_mul_of_nonneg_left hq (sq_nonneg R),show 0 ≤ R*Q*J by positivity]
  have hw : k^2*(R+Q)^2 ≤ 1/4 := (curvature_small hk hc hR hQ).2
  change 8*k^2*R^2*Q^2*J ≤ J^2
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ k^2*J),
    mul_le_mul_of_nonneg_right hw (sq_nonneg J)]

theorem side_cap (hR : 0 < R) (hQ : 0 < Q) (hk : 0 ≤ k) (hc : k*(R+Q) ≤ 1/2)
    (hx : |x| ≤ R) (hy : |y| ≤ Q) :
    sideLoss R Q k x y ≤ (13*(max (R^2) (Q^2))^2+2*R^2*Q^2)*(x^2+y^2) := by
  let J := max (R^2) (Q^2)
  have ha := square_charge hk hc hx hy
  have hm := mixed_cap (k := k) hx hy (ha.1.trans ha.2)
  have hv : (-k^2*(x+y))^2+(-k^2*(x+y))^2 ≤ (2*k^2)^2*(x^2+y^2) := by
    linarith only [show 0 ≤ k^4*(x-y)^2 by positivity]
  have hn := drift_cap hx hy (by positivity) hv
  unfold driftLoss at hn
  have hd := mul_le_mul_of_nonneg_right (side_rate hR hQ hk hc) (by positivity : 0 ≤ x^2+y^2)
  have h₁ : pad Q y ≤ J^2 :=
    (pad_range hy).2.trans (by
      rw [show Q^4=(Q^2)^2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) (le_max_right _ _) _)
  have h₂ : pad R x ≤ J^2 :=
    (pad_range hx).2.trans (by
      rw [show R^4=(R^2)^2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) (le_max_left _ _) _)
  have hs : 0 ≤ x^2*pad Q y+y^2*pad R x :=
    add_nonneg (mul_nonneg (sq_nonneg _) (pad_range hy).1)
      (mul_nonneg (sq_nonneg _) (pad_range hx).1)
  unfold sideLoss
  unfold J at h₁ h₂
  linarith only [hm,hn,hd,mul_le_mul_of_nonneg_left h₁ (sq_nonneg x),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg y),mul_nonneg
      (by positivity : 0 ≤ k^2*(x+y)^2) hs]

end Island

end Fusion.Transport
