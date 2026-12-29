module

public import Fusion.Transport.HingeMotion

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Fusion.Transport

open Real MeasureTheory

namespace Island

open CellTest Geometry

variable {S : Cell} {u w : Test} {v : Flow S} {k θ x y t ζ : ℝ}

theorem diffusion_positive (ha : admissible S k θ) (u : Test) (z : Rect S) :
    0 ≤ dissipation k θ u z := by
  obtain ⟨hl,hu,_⟩ := metric_range ha.1.le ha.2.1 ha.2.2.1
    (abs_le.mpr z.1.property) (abs_le.mpr z.2.property)
  have he : 0 < strength k θ z.1 z.2 := one_div_pos.mpr hu
  unfold dissipation
  positivity

theorem noise_bound (ha : admissible S k θ) (u : Test) (z : Rect S) :
    3/8*S.a^2*((deriv (diagonal z.1 z.2 (-1) u) 0)^2+
      (deriv (diagonal z.1 z.2 1 u) 0)^2) ≤ dissipation k θ u z := by
  have hx := abs_le.mpr z.1.property
  have hy := abs_le.mpr z.2.property
  obtain ⟨hl,hu,_⟩ := metric_range ha.1.le ha.2.1 ha.2.2.1 hx hy
  have he : 0 < strength k θ z.1 z.2 := one_div_pos.mpr hu
  have hh := (height_range ha.1.le ha.2.1 hx hy).1
  unfold dissipation
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have hi := mul_le_mul_of_nonneg_right hh (sq_nonneg (deriv (diagonal z.1 z.2 1 u) 0))
  linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg S.a),
    mul_nonneg (sq_nonneg S.a) (sq_nonneg (deriv (diagonal z.1 z.2 (-1) u) 0))]

def gentle (w : Test) (x y : ℝ) : Prop :=
  (deriv (diagonal x y (-1) w) 0)^2+(deriv (diagonal x y 1 w) 0)^2 ≤ (x^2+y^2)/4

theorem ratio_noise (hw : ContDiff ℝ 2 w) (hp : ∀ z, 0 < w z)
    (hg : gentle w x y) (hu : |bendRatio t w (x,y)| ≤ 1) :
    3/4*(x^2+y^2) ≤ w (x,y)^2*((deriv (diagonal x y (-1) (bendRatio t w)) 0)^2+
      (deriv (diagonal x y 1 (bendRatio t w)) 0)^2) := by
  have hb : (bendRatio t w (x,y))^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have he (i : ℝ) :
      (y+i*x)^2 ≤ 2*(deriv (diagonal x y i w) 0)^2+
        2*w (x,y)^2*(deriv (diagonal x y i (bendRatio t w)) 0)^2 := by
    have hh := mul_le_mul_of_nonneg_left hb (sq_nonneg (deriv (diagonal x y i w) 0))
    rw [← ratio_deriv t x y i hw hp]
    linarith only [hh,sq_nonneg (deriv (diagonal x y i w) 0*bendRatio t w (x,y)-
      w (x,y)*deriv (diagonal x y i (bendRatio t w)) 0)]
  unfold gentle at hg
  linarith only [hg,he (-1),he 1]

theorem bend_noise (ha : admissible S k θ) (hw : ContDiff ℝ 2 w) (hp : ∀ z, 0 < w z)
    (z : Rect S) (hg : gentle w z.1 z.2) (hu : |bendRatio t w (point z)| ≤ 1) :
    (S.a^2/4)*(z.1.val^2+z.2.val^2) ≤
      w (point z)^2*dissipation k θ (bendRatio t w) z := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (noise_bound ha (bendRatio t w) z) (sq_nonneg _))
  have hi := mul_le_mul_of_nonneg_left (ratio_noise hw hp hg hu) (sq_nonneg S.a)
  unfold point
  linarith only [hi,mul_nonneg (sq_nonneg S.a) (by positivity : 0 ≤ z.1.val^2+z.2.val^2)]

theorem expanded_floor (ha : admissible S k θ) (hv : Island.transverse v ζ)
    (hw : ContDiff ℝ 2 w) (hp : ∀ z, 0 < w z) (z : Rect S) (hg : gentle w z.1 z.2)
    (hr : -(S.a^2/4)*(z.1.val^2+z.2.val^2) ≤ w (point z)*moving k θ v w z) (t : ℝ) :
    -hingeRate S k ζ*(z.1.val^2+z.2.val^2) ≤ moving k θ v (expandHinge t w) z := by
  let a := bendRatio t w (point z)
  have h₀ := hp (point z)
  have hs : 0 ≤ S.a^2/4*(z.1.val^2+z.2.val^2) := by positivity
  obtain ⟨hl,hu,hn,he,hq⟩ := round_range a
  have hh := (abs_le.mp (paid_current hv k z hl hu)).1
  rw [← neg_mul,mul_comm (current k v z)] at hh
  rw [expanded_rate _ _ _ _ hw hp,add_assoc]
  refine hh.trans (le_add_of_nonneg_right ?_)
  rcases le_total |a| 1 with hm|hm
  · have hi := bend_noise ha hw hp z hg hm
    apply nonneg_of_mul_nonneg_right _ h₀
    change 0 ≤ _*(rounding a * _ + _ * deriv (deriv roundUp) a * _)
    linarith only [mul_le_mul_of_nonneg_left hr hn,mul_le_mul_of_nonneg_left hi hq,
      mul_le_mul_of_nonneg_right he hs]
  have hi : deriv (deriv roundUp) a = 0 :=
    (round_formula a).2.2.1.trans (max_eq_right (sub_nonpos.mpr hm))
  have hj := le_antisymm (he.trans hi.le) hn
  change 0 ≤ rounding a * _ + _ * deriv (deriv roundUp) a * _
  rw [hi,hj]
  simp

end Island

end Fusion.Transport
