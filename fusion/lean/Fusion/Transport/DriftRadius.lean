module

public import Fusion.Transport.DriftTransform

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {v : Flow S} {k θ ν b : ℝ}

theorem curvature_radius (ha : admissible S k θ) (z : Rect S) :
    k^2*(z.1.val^2+z.2.val^2) ≤ 1/4 := by
  have he := radius_span (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)
  have hh : z.1.val^2+z.2.val^2 ≤ (S.R+S.Q)^2 := by
    linarith only [he,mul_pos S.span S.depth]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans
    (curvature_small ha.1.le ha.2.1 S.span S.depth).2

theorem radial_absolute (ha : admissible S k θ) (hv : limited v ν) (z : Rect S) :
    |advection v (potential k) z| ≤ 3*ν*(z.1.val^2+z.2.val^2) := by
  have he := flow_pair hv.1 (hv.2 z)
  have ht := curvature_radius ha z
  have hd : advection v (potential k) z =
      (2+4*k^2*(z.1.val^2+z.2.val^2))*(z.1.val*(v z).1+z.2.val*(v z).2) := by
    rw [advection,(diagonal_radius _ _ _ _).1,(diagonal_radius _ _ _ _).1]
    ring
  rw [hd,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2+4*k^2*(z.1.val^2+z.2.val^2)),
    mul_assoc (3:ℝ) ν]
  exact mul_le_mul (by linarith only [ht]) he (abs_nonneg _) (by norm_num)

private theorem transverse_square {x y H : ℝ} (k : ℝ) (hh : 3/4 ≤ H) :
    3*(x^2+y^2) ≤ (((1+2*k^2*(x^2+y^2))*(2*(x+ -1*y)))^2 +
      H*((1+2*k^2*(x^2+y^2))*(2*(x+1*y)))^2)/2 := by
  let t := 1+2*k^2*(x^2+y^2)
  have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have hw : 1 ≤ t^2 := one_le_pow₀ ht
  have he := mul_le_mul_of_nonneg_right hh (sq_nonneg (t*(2*(x+1*y))))
  have hf := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ x^2+y^2)
  change 3*(x^2+y^2) ≤ ((t*(2*(x+ -1*y)))^2 + H*(t*(2*(x+1*y)))^2)/2
  linarith only [he,hf,sq_nonneg (t*(x-y))]

theorem radial_square (ha : admissible S k θ) (z : Rect S) :
    3*S.a^2*(z.1.val^2+z.2.val^2) ≤ dissipation k θ (potential k) z := by
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  obtain ⟨hh,hp,_⟩ := metric_range ha.1.le ha.2.1 ha.2.2.1 hx hy
  have hr : 0 < strength k θ z.1 z.2 := one_div_pos.mpr hp
  have he := transverse_square (x := z.1.val) (y := z.2.val) k (height_range ha.1.le ha.2.1 hx hy).1
  rw [dissipation,(diagonal_radius k _ _ (-1)).1,(diagonal_radius k _ _ 1).1]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg S.a)]

theorem boosted_radius (ha : admissible S k θ) (hv : limited v ν) (hb : 0 ≤ b)
    (hc : 0 ≤ rate S θ ν b) (z : Rect S) :
    3*S.a^2 + rate S θ ν b*(z.1.val^2+z.2.val^2) ≤
      moving k θ v (fun p => probe (-b) (potential k p)) z := by
  have he : 1 ≤ exp (- -b*potential k (point z)) := by
    rw [one_le_exp_iff,neg_neg]
    unfold potential radius
    positivity
  rw [moving_probe k θ (-b) v (potential_smooth k)]
  refine (le_mul_of_one_le_left (by positivity) he).trans ?_
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [moving,rate]
  linarith only [generator_radius ha z,(abs_le.mp (radial_absolute ha hv z)).1,
    mul_le_mul_of_nonneg_left (radial_square ha z) hb]

theorem full_rate (S : Cell) (θ ν : ℝ) (ht : 0 ≤ θ) :
    0 < rate S θ ν (ν/S.a^2) := by
  have hp := S.layer
  have hD := zero_lt_one.trans_le (S.factor_one ht)
  rw [rate,show 3*(ν/S.a^2)*S.a^2 = 3*ν by field_simp,sub_add_cancel]
  positivity

end Island

end Fusion.Transport
